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

public import HomologyGrowth.AcyclicityTheory.Thick

@[expose] public section

/-!
# The thickening map
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory Shared Topology

noncomputable section

variable {n a : ℕ} {D : IDat n a}

/-! ### Transport -/

/-- `A` transports the frame `M` to `M'` and `W` into `W'`. -/
structure Tr (J A : MR n) (M M' : Fr n) (W W' : Sb n) : Prop where
  q : ∀ v, M'.q (A *ᵥ v) = M.q v
  iso : Aᵀ * J * A = J
  map : ∀ w ∈ W, A *ᵥ w ∈ W'

theorem Tr.pr_le {J A : MR n} {M M' : Fr n} {W W' : Sb n} (h : Tr J A M M' W W') (v : VR n) :
    pr M W v ≤ pr M' W' (A *ᵥ v) := by
  have := le_q_sub M' (A *ᵥ v) (h.map _ ((isPr M W).mem v))
  rw [← mulVec_sub, h.q, h.q, q_sub_op] at this; linarith

theorem Tr.du_le {J A : MR n} {M M' : Fr n} {W W' : Sb n} (h : Tr J A M M' W W') (v : VR n) :
    du J M W v ≤ du J M' W' (A *ᵥ v) :=
  Iso.du_le (du_nonneg _ _ _ _) fun w hw => by
    have := le_du J M' (A *ᵥ v) (h.map w hw)
    rwa [← bil_mul, h.iso, h.q] at this

theorem Tr.pv_eq {J A B : MR n} {M M' : Fr n} {W W' : ℕ → Sb n}
    (h : ∀ k, Tr J A M M' (W k) (W' k)) (h' : ∀ k, Tr J B M' M (W' k) (W k))
    (e : ∀ v, B *ᵥ A *ᵥ v = v) (hq : ∀ v, M'.q (A *ᵥ v) = M.q v) (K : ℕ) (v : VR n) :
    pv J M' W' K (A *ᵥ v) = pv J M W K v := by
  have e1 : (fun k => pr M' (W' k) (A *ᵥ v)) = fun k => pr M (W k) v := funext fun k => by
    have := (h' k).pr_le (A *ᵥ v); rw [e] at this; exact le_antisymm this ((h k).pr_le v)
  have e2 : (fun k => du J M' (W' k) (A *ᵥ v)) = fun k => du J M (W k) v := funext fun k => by
    have := (h' k).du_le (A *ᵥ v); rw [e] at this; exact le_antisymm this ((h k).du_le v)
  rw [pv, pv, e1, e2, hq]

theorem mem_Γ {g : GQ n} (hg : g ∈ D.Γ) {v : VQ n} (hv : v ∈ L0) : gm g *ᵥ v ∈ L0 := by
  have : gm g *ᵥ v ∈ im g L0 := mv_mem_im.2 hv
  rwa [hg.2] at this

theorem fl_map {g : GQ n} (hg : g ∈ D.Γ) {M M' : Fr n}
    (hq : ∀ v, M'.q (mr (gm g) *ᵥ v) = M.q v) (t : ℝ) :
    ∀ w ∈ fl D L0 M t, mr (gm g) *ᵥ w ∈ fl D L0 M' t := fun w hw =>
  (Submodule.span_le (p := (fl D L0 M' t).comap (toLin' (mr (gm g))))).2 (by
    rintro _ ⟨v, hv, ht, j, rfl⟩
    change mr (gm g) *ᵥ cR D j *ᵥ qr v ∈ fl D L0 M' t
    rw [mulVec_mulVec, (cen_U hg.1 _ (cR_mem D j)).eq, ← mulVec_mulVec, ← qr_mulVec]
    exact gen_mem (mem_Γ hg hv) (by rwa [qr_mulVec, hq]) (cR_mem D j)) hw

theorem tr_fl {g : GQ n} (hg : g ∈ D.Γ) {M M' : Fr n}
    (hq : ∀ v, M'.q (mr (gm g) *ᵥ v) = M.q v) (t : ℝ) :
    Tr (JR D) (mr (gm g)) M M' (fl D L0 M t) (fl D L0 M' t) :=
  ⟨hq, iso_U hg.1, fl_map hg hq t⟩

theorem Par.Pushed.common {Q : Par D} {M M' Φ Φ' : Fr n} (h : Q.Pushed L0 M Φ)
    (h' : Q.Pushed L0 M' Φ') :
    ∃ K, Flag (JR D) (Q.W L0 M) K ∧ Flag (JR D) (Q.W L0 M') K := by
  obtain ⟨K, f, -⟩ := h.ev
  obtain ⟨K', f', -⟩ := h'.ev
  exact ⟨K + K', f.mono (Nat.le_add_right K K'), f'.mono (Nat.le_add_left K' K)⟩

theorem Par.eqv {Q : Par D} {g : GQ n} (hg : g ∈ D.Γ) {M M' Φ Φ' : Fr n}
    (hq : ∀ v, M'.q (mr (gm g) *ᵥ v) = M.q v) (h : Q.Pushed L0 M Φ)
    (h' : Q.Pushed L0 M' Φ') (v : VR n) : Φ'.q (mr (gm g) *ᵥ v) = Φ.q v := by
  obtain ⟨K, f1, f2⟩ := h.common h'
  have hq' : ∀ v, M.q (mr (gm g⁻¹) *ᵥ v) = M'.q v := fun v => by
    rw [← hq, gm_inv, mr_gm_gi]
  rw [h.ev' f1, h'.ev' f2]
  exact Tr.pv_eq (W := Q.W L0 M) (W' := Q.W L0 M') (fun k => tr_fl hg hq _)
    (fun k => tr_fl (D.Γ.inv_mem hg) hq' _) (mr_gi_gm g) hq K v

theorem IsMean.tr {J : MR n} {F F' M : Fr n} {g : GQ n} (h : IsMean J F M)
    (hG : (mr (gm g))ᵀ * J * mr (gm g) = J)
    (e : ∀ v, F'.q (mr (gm g) *ᵥ v) = F.q v) (v : VR n) {M' : Fr n} (hJ : Jᵀ = J)
    (h' : IsMean J F' M') : M'.q (mr (gm g) *ᵥ v) = M.q v := by
  have m : IsMean J F' (M.mul (fr g⁻¹)) := by
    refine IsMean.congr (F := F.mul (fr g⁻¹)) (fun v => ?_) ?_
    · rw [Fr.q_mul, ← e]; exact congrArg F'.q (mr_gm_gi g v)
    · have c1 : cf (F.mul (fr g⁻¹)) (gr (M.mul (fr g⁻¹))) = cf F (gr M) := by
        rw [cf_mul, gr_mul, back_cf]
      have c2 : cf (F.mul (fr g⁻¹)) J = cf F J := by
        rw [cf_mul]; exact congrArg (cf F) hG
      rw [isMean_iff, c1, c2]; exact (isMean_iff _ _ _).1 h
  rw [h'.eq hJ m, Fr.q_mul]; exact congrArg M.q (mr_gi_gm g v)

/-! ### The convex model -/

/-- Points as matrices. -/
abbrev mx (x : PV n) : MR n := Matrix.of x

variable (D) in
/-- The convex set of compatible positive definite forms. -/
def Cv : Set (PV n) := {x | PD (mx x) ∧ Cpt D (mx x)}

theorem convex_Cv : Convex ℝ (Cv D) := by
  rintro x ⟨⟨sx, px⟩, cx⟩ y ⟨⟨sy, py⟩, cy⟩ s t hs ht hst
  change PD (s • mx x + t • mx y) ∧ Cpt D (s • mx x + t • mx y)
  refine ⟨⟨by rw [transpose_add, transpose_smul, transpose_smul, sx, sy], fun v hv => ?_⟩,
    fun z hz => ?_⟩
  · rw [qf_add, qf_smul, qf_smul]
    have := px v hv; have := py v hv
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa
    · positivity
  · rw [mul_add, Matrix.mul_smul, Matrix.mul_smul]
    exact ((cx z hz).smul_left s).add_left ((cy z hz).smul_left t)

/-- The action on forms. -/
def actM (g : GQ n) : PV n →ₗ[ℝ] PV n where
  toFun x := ((mr (gi g))ᵀ * mx x * mr (gi g) : MR n)
  map_add' x y := by
    change (mr (gi g))ᵀ * (mx x + mx y) * mr (gi g) = _
    rw [mul_add, add_mul]; rfl
  map_smul' c x := by
    change (mr (gi g))ᵀ * (c • mx x) * mr (gi g) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem mx_actM (g : GQ n) (x : PV n) : mx (actM g x) = (mr (gi g))ᵀ * mx x * mr (gi g) := rfl

theorem actM_mul (g h : GQ n) (x : PV n) : actM (g * h) x = actM g (actM h x) := by
  change mx (actM (g * h) x) = mx (actM g (actM h x))
  simp only [mx_actM, gi_mul, mr_mul, transpose_mul, mul_assoc]

theorem actM_one (x : PV n) : actM 1 x = x := by
  change mx (actM 1 x) = mx x
  simp [mx_actM]

theorem actM_mem {g : GQ n} (hg : g ∈ D.U) {x : PV n} (hx : x ∈ Cv D) : actM g x ∈ Cv D := by
  obtain ⟨F, hF⟩ := hx.1.exists_fr
  refine ⟨?_, hx.2.congr (cen_U (D.U.inv_mem hg))⟩
  rw [mx_actM, ← hF]
  have := pd_gr (F.mul (fr g⁻¹)); rwa [gr_mul] at this

/-! ### Neighbourhoods -/

/-- Entrywise distance. -/
def dst (x y : PV n) : ℝ := ∑ i, ∑ j, |y i j - x i j|

theorem abs_mul_le_nsq (v : VR n) (i j : Fin n) : |v i * v j| ≤ nsq v := by
  rw [abs_mul]
  nlinarith [sq_le_nsq v i, sq_le_nsq v j, sq_abs (v i), sq_abs (v j),
    sq_nonneg (|v i| - |v j|)]

theorem qf_sub_le (x y : PV n) (v : VR n) : |qf (mx y) v - qf (mx x) v| ≤ dst x y * nsq v := by
  rw [← qf_sub, dst, Finset.sum_mul, qf, bil, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |v i * ∑ j, (y i j - x i j) * v j| ≤ _
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_nsq v i j) (abs_nonneg _)

theorem near_cmp {x : PV n} {F : Fr n} (hF : gr F = mx x) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    ∀ᶠ y in 𝓝 x, ∀ F' : Fr n, gr F' = mx y → Cmp (1 + e) F F' := by
  obtain ⟨C, hC, H⟩ := Fr.exists_cmp Fr.one F
  have hc : Continuous fun y => dst x y * C := by unfold dst; fun_prop
  have h0 : dst x x * C < e / 2 := by simpa [dst] using he
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with y hy F' hF'
  have key : ∀ v, |F'.q v - F.q v| ≤ e / 2 * F.q v := fun v => by
    have h1 := qf_sub_le x y v
    rw [← hF, ← hF', qf_gr, qf_gr] at h1
    have h2 := H v
    rw [Fr.q_one] at h2
    have h3 : 0 ≤ dst x y := by unfold dst; positivity
    calc _ ≤ dst x y * (C * F.q v) := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hy.le (F.q_nonneg v)
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have k1 := (abs_le.1 (key v)).1
    have k2 := mul_le_mul_of_nonneg_left k1 he.le
    have k3 := mul_le_mul_of_nonneg_right he1 (mul_nonneg he.le (F.q_nonneg v))
    linarith
  · have := (abs_le.1 (key v)).2
    have := mul_nonneg he.le (F.q_nonneg v)
    linarith

/-! ### Assembly -/

/-- The data chosen at a point. -/
structure PCh (Q : Par D) (x : PV n) where
  F : Fr n
  M : Fr n
  Φ : Fr n
  hF : gr F = mx x
  mean : IsMean (JR D) F M
  adm : Adm D M
  pu : Q.Pushed L0 M Φ

theorem nonempty_ch (Q : Par D) {x : PV n} (hx : x ∈ Cv D) : Nonempty (PCh Q x) := by
  obtain ⟨F, hF⟩ := hx.1.exists_fr
  obtain ⟨M, h1, h2, h3⟩ := exists_cmean (D := D) (F := F) (hF ▸ hx.2)
  obtain ⟨Φ, h4⟩ := Q.exists_pushed D.good0 ⟨h2, h3⟩
  exact ⟨⟨F, M, Φ, hF, h1, ⟨h2, h3⟩, h4⟩⟩

theorem G0_mem : (D.G0 : PV n) ∈ Cv D := ⟨⟨D.G0_symm, D.G0_pos⟩, cpt_G0⟩

open Classical in
/-- The pushed frame at a point. -/
def phi (Q : Par D) (x : PV n) : Fr n :=
  if h : Nonempty (PCh Q x) then h.some.Φ else Fr.one

theorem phi_eq {Q : Par D} {x : PV n} (hx : x ∈ Cv D) : ∃ c : PCh Q x, phi Q x = c.Φ :=
  ⟨_, dite_eq_left (nonempty_ch Q hx)⟩

theorem cmp_mono5 {K : ℝ} (hK : 5 ≤ K) {F G : Fr n} (h1 : ∀ v, F.q v ≤ 5 * G.q v)
    (h2 : ∀ v, G.q v ≤ 5 * F.q v) : Cmp K F G :=
  ⟨fun v => (h1 v).trans (mul_le_mul_of_nonneg_right hK (G.q_nonneg v)),
    fun v => (h2 v).trans (mul_le_mul_of_nonneg_right hK (F.q_nonneg v))⟩

theorem PCh.loc {Q : Par D} {x : PV n} (c : PCh Q x) (hK : 5 ≤ Q.Kc) :
    ∀ᶠ y in 𝓝 x, y ∈ Cv D → Cmp Q.Kc c.Φ (phi Q y) := by
  obtain ⟨K, f, -⟩ := id c.pu.ev
  -- a common depth for all nearby means
  obtain ⟨δ, hδ, H⟩ := exists_min D.good0 c.M
  obtain ⟨K', hK'⟩ := pow_unbounded_of_one_lt (4 * Q.θ / δ) (by norm_num : (1 : ℝ) < 4)
  set N := K + K' with hN
  have w1 : 1 ≤ wt N := wt_zero ▸ wt_mono N.zero_le
  have i1 := iw_pos N
  have i2 : iw N ≤ 1 := (iw_anti N.zero_le).trans_eq iw_zero
  set e := iw N / (16 * wt N) with he
  have e0 : 0 < e := by positivity
  have e2 : 16 * wt N * e = iw N := by rw [he]; field_simp
  have e1 : e ≤ 1 := by nlinarith
  filter_upwards [near_cmp c.hF e0 e1] with y hy hyC
  obtain ⟨c', hc'⟩ := phi_eq (Q := Q) hyC
  rw [hc']
  obtain ⟨a1, a2⟩ := hy c'.F c'.hF
  have b1 := c.mean.le (JR_t D) c'.mean (by linarith) a1 a2
  have b2 := c'.mean.le (JR_t D) c.mean (by linarith) a2 a1
  have f1 := f.mono (Nat.le_add_right K K')
  have f2 : Flag (JR D) (Q.W L0 c'.M) N := by
    obtain ⟨_, g, -⟩ := id c'.pu.ev
    refine ⟨g.anti, g.iso, Submodule.span_eq_bot.2 ?_⟩
    rintro _ ⟨v, hv, ht, j, rfl⟩
    by_cases h0 : v = 0
    · subst h0; rw [show qr (0 : VQ n) = 0 by ext; simp, mulVec_zero]
    · exfalso
      have d1 := (H v hv h0).trans (b2 _)
      have d2 : 4 * Q.θ ≤ wt N * δ :=
        ((div_le_iff₀ hδ).1 hK'.le).trans
          (mul_le_mul_of_nonneg_right (wt_mono (Nat.le_add_left K' K)) hδ.le)
      have d3 := mul_le_mul_of_nonneg_left d2 i1.le
      have d4 : iw N * (wt N * δ) = δ := by rw [← mul_assoc, iw_wt, one_mul]
      have d5 := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 + e)
      have d6 : 0 ≤ Q.θ * iw N := mul_nonneg Q.θ_pos.le i1.le
      have d7 := mul_le_mul_of_nonneg_right e1 d6
      linarith
  exact cmp_mono5 hK (Par.cmp D.good0 c'.adm c.adm c'.pu c.pu f2 f1 e0.le e1 e2.le b1 b2)
    (Par.cmp D.good0 c.adm c'.adm c.pu c'.pu f1 f2 e0.le e1 e2.le b2 b1)

theorem PCh.eqv {Q : Par D} {x : PV n} (c : PCh Q x) (hx : x ∈ Cv D) (g : D.Γ) (hK : 5 ≤ Q.Kc) :
    Cmp Q.Kc ((phi Q (actM g.1 x)).mul (fr g.1)) c.Φ := by
  obtain ⟨c', hc'⟩ := phi_eq (Q := Q) (actM_mem g.2.1 hx)
  rw [hc']
  have e : ∀ v, c'.F.q (mr (gm g.1) *ᵥ v) = c.F.q v := fun v => by
    rw [← qf_gr, ← qf_gr, c'.hF, c.hF, mx_actM, qf_congr, mr_gi_gm]
  have hq := fun v => c.mean.tr (iso_U g.2.1) e v (JR_t D) c'.mean
  have E : ∀ v, ((c'.Φ).mul (fr g.1)).q v = c.Φ.q v := fun v => by
    rw [Fr.q_mul]; exact Par.eqv g.2 hq c.pu c'.pu v
  refine cmp_mono5 hK (fun v => ?_) (fun v => ?_) <;> rw [E] <;> linarith [c.Φ.q_nonneg v]

/-- The thickening map. -/
def push (Q : Par D) : D.Push where
  C := Cv D
  cv := convex_Cv
  act g := actM g.1
  x0 := D.G0
  x0_mem := G0_mem
  act_mem g _ hx := actM_mem g.2.1 hx
  act_one x _ := actM_one x
  act_mul g h x _ := actM_mul g.1 h.1 x
  K := Q.Kc
  one_le := by linarith [Q.Kc_ge.1]
  Φ := phi Q
  thick x hx := by
    obtain ⟨c, hc⟩ := phi_eq (Q := Q) hx
    rw [hc]; exact Par.thick D.good0 c.adm c.pu
  eqv g x hx := by
    obtain ⟨c, hc⟩ := phi_eq (Q := Q) hx
    rw [hc]; exact c.eqv hx g (by linarith [Q.Kc_ge.1])
  loc x hx := by
    obtain ⟨c, hc⟩ := phi_eq (Q := Q) hx
    rw [hc]; exact ⟨_, c.loc (by linarith [Q.Kc_ge.1]), fun y hy => hy⟩
  ex L hL := by
    obtain ⟨c⟩ := nonempty_ch Q G0_mem
    obtain ⟨Φ, h⟩ := Q.exists_pushed hL c.adm
    exact ⟨Φ, Par.thick hL c.adm h⟩

end

end AcyclicityTheory.Iso

/-- Existence of thickening maps. -/
theorem AcyclicityTheory.pushC : Shared.PushC := fun _ _ _ =>
  ⟨AcyclicityTheory.Iso.push AcyclicityTheory.Iso.nonempty_par.some⟩
