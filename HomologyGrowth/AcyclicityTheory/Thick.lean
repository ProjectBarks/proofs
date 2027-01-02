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

public import HomologyGrowth.AcyclicityTheory.Alg

@[expose] public section

/-!
# The flag of short vectors and thickness of the pushed frame
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory Shared

noncomputable section

variable {n a : ℕ} {D : IDat n a}

/-! ### Bilinear preliminaries -/

theorem bil_addr (M : MR n) (x y z : VR n) : bil M x (y + z) = bil M x y + bil M x z := by
  rw [bil, mulVec_add, dotProduct_add]; rfl
theorem bil_addl (M : MR n) (x y z : VR n) : bil M (x + y) z = bil M x z + bil M y z :=
  add_dotProduct _ _ _
theorem bil_smulr (M : MR n) (c : ℝ) (x y : VR n) : bil M x (c • y) = c * bil M x y := by
  rw [bil, mulVec_smul, dotProduct_smul]; rfl
theorem bil_smull (M : MR n) (c : ℝ) (x y : VR n) : bil M (c • x) y = c * bil M x y :=
  smul_dotProduct _ _ _

/-- The left orthogonal of a set. -/
def orthL (J : MR n) (s : Set (VR n)) : Sb n where
  carrier := {x | ∀ y ∈ s, bil J x y = 0}
  add_mem' hx hx' y hy := by rw [bil_addl, hx y hy, hx' y hy, add_zero]
  zero_mem' y _ := zero_dotProduct _
  smul_mem' c x hx y hy := by rw [bil_smull, hx y hy, mul_zero]

theorem orth_span {J : MR n} (hJ : Jᵀ = J) {s t : Set (VR n)}
    (h : ∀ x ∈ s, ∀ y ∈ t, bil J x y = 0) :
    ∀ x ∈ Submodule.span ℝ s, ∀ y ∈ Submodule.span ℝ t, bil J x y = 0 := by
  have h1 : Submodule.span ℝ t ≤ orthL J s :=
    Submodule.span_le.2 fun y hy x hx => by rw [symm_bil hJ]; exact h x hx y hy
  exact fun x hx => (Submodule.span_le (p := orthL J (Submodule.span ℝ t))).2
    (fun x hx y hy => by rw [symm_bil hJ]; exact h1 hy x hx) hx

theorem qr_ne {x : VQ n} (hx : x ≠ 0) : qr x ≠ 0 := fun h => hx (funext fun i => by
  simpa using congrFun h i)

/-! ### The flag -/

variable (D) in
/-- Generators of the span of short vectors. -/
def gen (L : Lat n) (M : Fr n) (t : ℝ) : Set (VR n) :=
  {w | ∃ v ∈ L, M.q (qr v) ≤ t ∧ ∃ j, w = cR D j *ᵥ qr v}

variable (D) in
/-- The span, under the algebra, of the lattice vectors of length at most `t`. -/
def fl (L : Lat n) (M : Fr n) (t : ℝ) : Sb n := Submodule.span ℝ (gen D L M t)

theorem fl_mono {L : Lat n} {M M' : Fr n} {t t' : ℝ}
    (h : ∀ v, M.q v ≤ t → M'.q v ≤ t') : fl D L M t ≤ fl D L M' t' :=
  Submodule.span_mono fun _ ⟨v, hv, ht, j, e⟩ => ⟨v, hv, h _ ht, j, e⟩

theorem alg_mv_mem {W : Sb n} {v : VR n} (h : ∀ j, cR D j *ᵥ v ∈ W) {x : MR n}
    (hx : x ∈ D.algR) : x *ᵥ v ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => rw [zero_mulVec]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [add_mulVec]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mulVec]; exact W.smul_mem c h

theorem gen_mem {L : Lat n} {M : Fr n} {t : ℝ} {v : VQ n} (hv : v ∈ L) (ht : M.q (qr v) ≤ t)
    {x : MR n} (hx : x ∈ D.algR) : x *ᵥ qr v ∈ fl D L M t :=
  alg_mv_mem (D := D) (fun j => Submodule.subset_span (s := gen D L M t) ⟨v, hv, ht, j, rfl⟩) hx

theorem mem_fl {L : Lat n} {M : Fr n} {t : ℝ} {v : VQ n} (hv : v ∈ L) (ht : M.q (qr v) ≤ t) :
    qr v ∈ fl D L M t := by simpa using gen_mem (D := D) hv ht (one_memR D)

theorem fl_stab {L : Lat n} {M : Fr n} {t : ℝ} {x : MR n} (hx : x ∈ D.algR) :
    ∀ w ∈ fl D L M t, x *ᵥ w ∈ fl D L M t := fun w hw =>
  (Submodule.span_le (p := (fl D L M t).comap (toLin' x))).2 (by
    rintro _ ⟨v, hv, ht, j, rfl⟩
    change x *ᵥ cR D j *ᵥ qr v ∈ fl D L M t
    rw [mulVec_mulVec]; exact gen_mem hv ht (mul_memR D hx (cR_mem D j))) hw

theorem exists_gen {L : Lat n} {M : Fr n} {t : ℝ} {v : VR n}
    (h : ¬ ∀ w ∈ fl D L M t, bil (JR D) w v = 0) : ∃ w ∈ gen D L M t, bil (JR D) w v ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h fun w hw => (Submodule.span_le (p := orthL (JR D) {v})).2
    (fun w hw y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hc w hw) hw v rfl

/-- Nonzero lattice vectors are bounded below. -/
theorem exists_min {L : Lat n} (hL : D.Good L) (M : Fr n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ L, v ≠ 0 → δ ≤ M.q (qr v) := by
  obtain ⟨P, rfl⟩ := hL.basis
  obtain ⟨C, hC, H⟩ := Fr.exists_cmp Fr.one (M.mul (fr P))
  refine ⟨1 / C, by positivity, fun v hv h0 => ?_⟩
  obtain ⟨z, hz⟩ := exists_zq (mem_im.1 hv)
  have e : qr v = mr (gm P) *ᵥ zr z := by rw [← qr_zq, hz, ← qr_mulVec, gm_gi_v]
  have h1 := H (zr z)
  rw [Fr.q_one, Fr.q_mul] at h1
  have h2 : 1 ≤ nsq (zr z) := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hc; push Not at hc
      have : qr v = 0 := by rw [e, show z = 0 from funext hc]; ext; simp [zr, mulVec, dotProduct]
      exact qr_ne h0 this
    refine le_trans ?_ (sq_le_nsq _ i)
    have := IsI.one_le (isI_int (z i)) (by exact_mod_cast hi)
    simpa [zr] using this
  rw [e, div_le_iff₀ hC, mul_comm]; exact h2.trans h1

theorem one_le_bil {L : Lat n} (hL : D.Good L) {v w : VQ n} (hv : v ∈ L) (hw : w ∈ L)
    (j : Fin a) (h : bil (JR D) (cR D j *ᵥ qr v) (qr w) ≠ 0) :
    1 ≤ bil (JR D) (cR D j *ᵥ qr v) (qr w) ^ 2 := by
  rw [cR, ← qr_mulVec, JR, bil_mr] at *
  exact IsI.one_le (hL.int hw _ (hL.stab j v hv)) (by exact_mod_cast h)

theorem first_fail {p : ℕ → Prop} {K : ℕ} (hK : ¬ p K) : ¬ p 0 ∨ ∃ i, p i ∧ ¬ p (i + 1) := by
  induction K with
  | zero => exact Or.inl hK
  | succ K ih =>
    by_cases h : p K
    · exact Or.inr ⟨K, h, hK⟩
    · exact ih h

/-! ### Parameters -/

variable (D) in
/-- Uniform constants. -/
structure Par where
  C : ℝ
  hC : 1 ≤ C
  opb : ∀ F : Fr n, Cpt D (gr F) → ∀ j v, F.q (cR D j *ᵥ v) ≤ C * F.q v

theorem nonempty_par : Nonempty (Par D) :=
  let ⟨C, hC, h⟩ := exists_opb (D := D); ⟨⟨C, hC, h⟩⟩

/-- An admissible frame. -/
def Adm (D : IDat n a) (M : Fr n) : Prop := SD (JR D) M ∧ Cpt D (gr M)

namespace Par
variable (Q : Par D)

/-- The threshold. -/
def θ : ℝ := 1 / (8 * Q.C)

theorem C_pos : 0 < Q.C := by linarith [Q.hC]
theorem θ_pos : 0 < Q.θ := by have := Q.C_pos; unfold θ; positivity
theorem Cθ : Q.C * Q.θ = 1 / 8 := by have := Q.C_pos; unfold θ; field_simp

/-- The flag. -/
def W (L : Lat n) (M : Fr n) (k : ℕ) : Sb n := fl D L M (Q.θ * iw k)

theorem gen_le {L : Lat n} {M : Fr n} (hM : Adm D M) {t : ℝ} {w : VR n}
    (hw : w ∈ gen D L M t) : M.q w ≤ Q.C * t := by
  obtain ⟨v, -, ht, j, rfl⟩ := hw
  exact (Q.opb M hM.2 j _).trans (mul_le_mul_of_nonneg_left ht Q.C_pos.le)

theorem orth {L : Lat n} (hL : D.Good L) {M : Fr n} (hM : Adm D M) {t t' : ℝ}
    (ht : t ≤ 4 * Q.θ) (ht' : t' ≤ 4 * Q.θ) :
    ∀ x ∈ fl D L M t, ∀ y ∈ fl D L M t', bil (JR D) x y = 0 := by
  refine orth_span (JR_t D) fun x hx y hy => ?_
  have b : ∀ {t w}, t ≤ 4 * Q.θ → w ∈ gen D L M t → M.q w ≤ 1 / 2 := fun ht hw => by
    have := mul_le_mul_of_nonneg_left ht Q.C_pos.le
    linarith [Q.gen_le hM hw, Q.Cθ]
  have b1 := b ht hx
  have b2 := b ht' hy
  obtain ⟨v, hv, -, j, rfl⟩ := hx
  obtain ⟨v', hv', -, j', rfl⟩ := hy
  by_contra h0
  have h1 := hM.1.bnd (JR_t D) (cR D j *ᵥ qr v) (cR D j' *ᵥ qr v')
  have h2 : 1 ≤ bil (JR D) (cR D j *ᵥ qr v) (cR D j' *ᵥ qr v') ^ 2 := by
    rw [show cR D j' *ᵥ qr v' = qr (D.c j' *ᵥ v') from (qr_mulVec _ _).symm] at h0 ⊢
    exact one_le_bil hL hv (hL.stab j' v' hv') j h0
  have := mul_le_mul b1 b2 (M.q_nonneg _) (by norm_num)
  linarith

theorem lev_le (k : ℕ) : Q.θ * iw k ≤ Q.θ :=
  mul_le_of_le_one_right Q.θ_pos.le ((iw_anti k.zero_le).trans_eq iw_zero)

theorem lev_le4 (k : ℕ) : Q.θ * iw k ≤ 4 * Q.θ := by linarith [Q.lev_le k, Q.θ_pos]

theorem exists_flag {L : Lat n} (hL : D.Good L) {M : Fr n} (hM : Adm D M) :
    ∃ K, Flag (JR D) (Q.W L M) K := by
  obtain ⟨δ, hδ, H⟩ := exists_min hL M
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * Q.θ / δ) (by norm_num : (1 : ℝ) < 4)
  refine ⟨K, fun k l hkl => fl_mono fun v hv => hv.trans
    (mul_le_mul_of_nonneg_left (iw_anti hkl) Q.θ_pos.le),
    Q.orth hL hM (Q.lev_le4 0) (Q.lev_le4 0), ?_⟩
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨v, hv, ht, j, rfl⟩
  by_cases h0 : v = 0
  · subst h0; rw [show qr (0 : VQ n) = 0 by ext; simp, mulVec_zero]
  · have h1 := (H v hv h0).trans ht
    have h2 : 2 * Q.θ ≤ wt K * δ := (div_le_iff₀ hδ).1 hK.le
    have h3 := mul_le_mul_of_nonneg_left h2 (iw_pos K).le
    have h4 : iw K * (wt K * δ) = δ := by rw [← mul_assoc, iw_wt, one_mul]
    linarith

end Par

theorem Flag.mono {J : MR n} {W : ℕ → Sb n} {K L : ℕ} (h : Flag J W K) (hL : K ≤ L) :
    Flag J W L := ⟨h.anti, h.iso, h.bot' hL⟩

/-- `Φ` is a pushed frame for `M` and `L`. -/
structure Par.Pushed (Q : Par D) (L : Lat n) (M Φ : Fr n) : Prop where
  adm : Adm D Φ
  ev : ∃ K, Flag (JR D) (Q.W L M) K ∧ ∀ L', K ≤ L' → ∀ v, Φ.q v = pv (JR D) M (Q.W L M) L' v

namespace Par
variable {Q : Par D} {L : Lat n} {M Φ : Fr n}

theorem exists_pushed (Q : Par D) (hL : D.Good L) (hM : Adm D M) : ∃ Φ, Q.Pushed L M Φ := by
  obtain ⟨K, hK⟩ := Q.exists_flag hL hM
  obtain ⟨Φ, h1, h2, h3⟩ := exists_push (JR_t D) hM.1 hK
  have c : ∀ k, ∀ x ∈ D.algR, Commute x (op M (Q.W L M k)) := fun k x hx =>
    ((isPr M _).comm (hM.2.adj' hx) (fl_stab hx) (fl_stab (ad0_mem hx))).symm
  exact ⟨Φ, ⟨h1, hM.2.trans fun x hx => h3 x fun k =>
    ⟨c k x hx, by rw [hM.2.sw_conj hM.1 hx]; exact c k _ (kap_mem hx)⟩⟩, K, hK, h2⟩

/-- The constant. -/
def Kc (Q : Par D) : ℝ := Q.C + 64 * Q.C ^ 2 + 8

theorem Kc_ge (Q : Par D) : 8 ≤ Q.Kc ∧ Q.C ≤ Q.Kc := by
  unfold Kc; constructor <;> nlinarith [Q.hC]

theorem gap (hL : D.Good L) (hM : Adm D M) (h : Q.Pushed L M Φ) {x : VQ n} (hx : x ∈ L)
    (h0 : x ≠ 0) : Q.θ ≤ Φ.q (qr x) := by
  obtain ⟨K, hK, he⟩ := h.ev
  rw [he K le_rfl]
  have hθ := Q.θ_pos
  have long : ∀ k, qr x ∉ Q.W L M k → Q.θ ≤ wt k * M.q (qr x) := fun k hk => by
    have : Q.θ * iw k < M.q (qr x) := not_le.1 fun h => hk (mem_fl hx h)
    have := mul_le_mul_of_nonneg_left this.le (wt_pos k).le
    rwa [mul_left_comm, mul_comm (wt k), iw_wt, mul_one] at this
  rcases first_fail (p := fun k => qr x ∈ Q.W L M k) (K := K)
    (by rw [hK.bot]; exact qr_ne h0) with hn | ⟨i, hi, hn⟩
  · have := long 0 hn
    rw [wt_zero, one_mul] at this
    rcases first_fail (p := fun k => ¬ ∀ w ∈ Q.W L M k, bil (JR D) w (qr x) = 0) (K := K)
      (not_not.2 fun w hw => by
        rw [hK.bot] at hw; rw [(Submodule.mem_bot ℝ).1 hw]; exact zero_dotProduct _) with
      hp | ⟨i, hi, hp⟩
    · have := le_pv_of_perp (JR_t D) hM.1 hK (not_not.1 hp)
      rw [iw_zero, one_mul] at this; linarith
    · have b1 := le_pv_of_perp (JR_t D) hM.1 hK (not_not.1 hp)
      obtain ⟨w, hw, hne⟩ := exists_gen hi
      have b2 := le_du (JR D) M (qr x) (Submodule.subset_span hw)
      have b3 := Q.gen_le hM hw
      rw [← mul_assoc, Q.Cθ] at b3
      have b4 : 1 ≤ bil (JR D) w (qr x) ^ 2 := by
        obtain ⟨v, hv, -, j, rfl⟩ := hw; exact one_le_bil hL hv hx j hne
      have b5 := b2.trans (mul_le_mul b3 (du_le_q (JR_t D) hM.1 _ _) (du_nonneg _ _ _ _)
          (by have := iw_pos i; positivity))
      rw [iw_succ i] at b5
      have : Q.θ ≤ 1 := by
        have := Q.Cθ; nlinarith [Q.hC]
      linarith
  · have b1 := le_pv_of_mem (M := M) hK hi (qr_ne h0)
    exact (long _ hn).trans b1

theorem thick (hL : D.Good L) (hM : Adm D M) (h : Q.Pushed L M Φ) : D.Thick Q.Kc L Φ := by
  obtain ⟨k8, kC⟩ := Q.Kc_ge
  have b := h.adm.1.bnd (JR_t D)
  refine ⟨fun o => ?_, ?_, fun x hx h0 => ?_⟩
  · cases o with
    | none => exact b.mono (by linarith) Φ.q_nonneg
    | some j =>
      intro x y
      change bil (mr (gm D.J * D.c j)) x y ^ 2 ≤ _
      rw [mr_mul, bil_r]
      refine (b x _).trans ?_
      have := mul_le_mul_of_nonneg_left ((Q.opb Φ h.adm.2 j y).trans
        (mul_le_mul_of_nonneg_right kC (Φ.q_nonneg y))) (Φ.q_nonneg x)
      linarith
  · refine Bnd.mono (K := 1) (fun ξ η => ?_) (by linarith) Φ.d_nonneg
    obtain ⟨x, rfl⟩ : ∃ x, JR D *ᵥ x = ξ := ⟨JRi D *ᵥ ξ, (fr D.J).A_B ξ⟩
    obtain ⟨y, rfl⟩ : ∃ y, JR D *ᵥ y = η := ⟨JRi D *ᵥ η, (fr D.J).A_B η⟩
    have : bil (mr (gi D.J)) (JR D *ᵥ x) (JR D *ᵥ y) = bil (JR D) x y := by
      rw [← bil_r, show mr (gi D.J) * JR D = 1 from (fr D.J).BA, ← bil_l, JR_t, mul_one]
    rw [this, h.adm.1.d (JR_t D), h.adm.1.d (JR_t D)]
    exact b x y
  · have g := gap hL hM h hx h0
    have hθ := Q.θ_pos
    have e : 64 * Q.C ^ 2 * (Q.θ * Q.θ) = 1 := by
      calc _ = 64 * ((Q.C * Q.θ) * (Q.C * Q.θ)) := by ring
        _ = 1 := by rw [Q.Cθ]; norm_num
    rw [← e, mul_assoc Q.Kc]
    have : 64 * Q.C ^ 2 ≤ Q.Kc := by unfold Kc; linarith [Q.hC]
    have := Φ.q_nonneg (qr x)
    gcongr

theorem Pushed.ev' {K : ℕ} (h : Q.Pushed L M Φ) (hK : Flag (JR D) (Q.W L M) K) (v : VR n) :
    Φ.q v = pv (JR D) M (Q.W L M) K v := by
  obtain ⟨K1, f1, e1⟩ := h.ev
  exact (e1 K1 le_rfl v).trans ((f1.pv_eq M (Nat.le_add_right K1 K) v).symm.trans
    (hK.pv_eq M (Nat.le_add_left K K1) v))

theorem shift (Q : Par D) {M' : Fr n} {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (c : ∀ x, M.q x ≤ (1 + e) * M'.q x) {t : ℝ} (ht : 0 ≤ t) :
    fl D L M' t ≤ fl D L M (4 * t) := fl_mono fun x hx => by
  have := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 + e)
  have := mul_le_mul_of_nonneg_right he1 ht
  linarith [c x]

theorem shift' (Q : Par D) {M' : Fr n} {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (c : ∀ x, M.q x ≤ (1 + e) * M'.q x) (k : ℕ) : Q.W L M' (k + 1) ≤ Q.W L M k := by
  have := Q.shift (L := L) he he1 c (mul_nonneg Q.θ_pos.le (iw_pos (k + 1)).le)
  rwa [W, W, iw_succ k, mul_left_comm]

/-- Comparison of pushed frames. -/
theorem cmp {M' Φ' : Fr n} (hL : D.Good L) (hM : Adm D M) (hM' : Adm D M')
    (h : Q.Pushed L M Φ) (h' : Q.Pushed L M' Φ') {K : ℕ} (hK : Flag (JR D) (Q.W L M) K)
    (hK' : Flag (JR D) (Q.W L M') K) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (he2 : 16 * wt K * e ≤ iw K)
    (c1 : ∀ x, M.q x ≤ (1 + e) * M'.q x) (c2 : ∀ x, M'.q x ≤ (1 + e) * M.q x) (v : VR n) :
    Φ'.q v ≤ 5 * Φ.q v := by
  rw [h.ev' hK, h'.ev' hK']
  have s3 : ∀ x ∈ Q.W L M 0, ∀ y ∈ Q.W L M' 0, bil (JR D) x y = 0 := fun x hx y hy =>
    Q.orth hL hM (Q.lev_le4 0) (by linarith [Q.lev_le 0]) x hx y
      (Q.shift he he1 c1 (mul_nonneg Q.θ_pos.le (iw_pos 0).le) hy)
  have b1 := pv_le (JR_t D) hM.1 hM'.1 hK hK' (Q.shift' he he1 c1) (Q.shift' he he1 c2) s3 he
    he1 c1 c2 v
  have b2 := le_pv (JR_t D) hM.1 hK v
  have b3 := mul_le_mul_of_nonneg_right he2 (M.q_nonneg v)
  linarith

end Par

end

end AcyclicityTheory.Iso
