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

public import ThinPart.Shared.Exp.GTor
public import ThinPart.Shared.Exp.Open

@[expose] public section

set_option linter.all false

/-!
# Expansion at an arbitrary prime

If some eigenvalue of a regular element has nonzero trace over the decomposition group of `w`,
there is a rational point `s` of its torus supported on the orbit of `w` with nontrivial
divisor at `w`. The vectors whose weights have positive order at `s` form a nilpotent
subalgebra containing a nonzero vector fixed by the decomposition group, and the exponentials
of such vectors lie in the closure of every group with open closure normalized by `s`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Exp

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Tor Shared.Torus
  NumberField

noncomputable section

/-! ### Continuity -/

section Ct
variable {D : ℕ} {L : Type} [Field L] [NumberField L] (w : Pm L)

/-- `f` is continuous at `w`. -/
def Ct (f : Mat D L → Mat D L) : Prop :=
  ∀ (A : Mat D L) (K : ℤ), ∃ K' : ℤ, ∀ B, Dm w K' (B - A) → Dm w K (f B - f A)

variable {w} {f g : Mat D L → Mat D L}

theorem ct_id : Ct w (fun A : Mat D L => A) := fun _ K => ⟨K, fun _ h => h⟩

theorem ct_const (C : Mat D L) : Ct w fun _ => C :=
  fun _ _ => ⟨0, fun _ _ => by rw [sub_self]; exact dm_zero⟩

theorem Ct.add (hf : Ct w f) (hg : Ct w g) : Ct w fun A => f A + g A := fun A K =>
  let ⟨a, ha⟩ := hf A K; let ⟨b, hb⟩ := hg A K
  ⟨max a b, fun B h => by
    rw [add_sub_add_comm]; exact (ha B (h.mono (le_max_left _ _))).add (hb B (h.mono (le_max_right _ _)))⟩

theorem Ct.smul (hf : Ct w f) (r : L) : Ct w fun A => r • f A := fun A K =>
  let ⟨a, ha⟩ := hf A (K - ord w r)
  ⟨a, fun B h => by
    rw [← smul_sub]; exact Dm.smul' (dp_self w r) (ha B h) (by omega)⟩

theorem Ct.mul (hf : Ct w f) (hg : Ct w g) : Ct w fun A => f A * g A := fun A K => by
  obtain ⟨l, hl, h1, h2⟩ := exists_dm₂ w (f A) (g A)
  obtain ⟨a, ha⟩ := hf A (max K 0 - 2 * l)
  obtain ⟨b, hb⟩ := hg A (max K 0 - 2 * l)
  refine ⟨max a b, fun B h => (dm_mul_sub h1 h2 (ha B (h.mono (le_max_left _ _)))
    (hb B (h.mono (le_max_right _ _))) hl ?_).mono (le_max_left _ _)⟩
  have := le_max_right K 0; omega

theorem Ct.pow (hf : Ct w f) (n : ℕ) : Ct w fun A => f A ^ n := by
  induction n with
  | zero => simpa using ct_const (w := w) (1 : Mat D L)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem ct_sum {ι : Type} (s : Finset ι) {f : ι → Mat D L → Mat D L} (h : ∀ i, Ct w (f i)) :
    Ct w fun A => ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ct_const (w := w) (0 : Mat D L)
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem Ct.exp (hf : Ct w f) : Ct w fun A => nilExp (f A) :=
  ct_sum _ fun i => (hf.pow i).smul _

/-! ### Exponentials -/

variable (c : Bracket D L)

/-- The exponential of `ad y`, or `1` if `ad y` is not nilpotent. -/
def ex (y : Vec D L) : (Mat D L)ˣ :=
  open Classical in if h : IsNilpotent (ad c y) then expU h else 1

variable {c} {y : Vec D L}

theorem coe_ex (h : IsNilpotent (ad c y)) : (ex c y : Mat D L) = nilExp (ad c y) := by
  rw [ex, dif_pos h, nilExp_eq h]; rfl

theorem coe_ex_inv (h : IsNilpotent (ad c y)) :
    (((ex c y)⁻¹ : (Mat D L)ˣ) : Mat D L) = nilExp (-ad c y) := by
  rw [ex, dif_pos h, nilExp_eq h.neg]; rfl

theorem ex_mem (hc : IsSemisimple c) (h : IsNilpotent (ad c y)) : ex c y ∈ autGroup c := by
  rw [ex, dif_pos h]; exact preserves_exp hc h

theorem nil_conj {s : (Mat D L)ˣ} (hs : s ∈ autGroup c) (h : IsNilpotent (ad c y)) :
    IsNilpotent (ad c ((s : Mat D L) *ᵥ y)) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [ad_mulVec_cju hs, ← cju_pow, hn]; simp [cju]⟩

theorem conj_ex {s : (Mat D L)ˣ} (hs : s ∈ autGroup c) (h : IsNilpotent (ad c y)) :
    s * ex c y * s⁻¹ = ex c ((s : Mat D L) *ᵥ y) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_ex h, coe_ex (nil_conj hs h)]
  exact nilExp_intertwine (mul_ad_of_preserves hs y)

theorem nilExp_map {D : ℕ} {F F' : Type} [Field F] [Field F'] (f : F →+* F') (A : Mat D F) :
    (nilExp A).map f = nilExp (A.map f) := by
  change f.mapMatrix _ = _
  rw [nilExp, nilExp, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((i.factorial : F)⁻¹ • A ^ i).map f = _
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_inv₀, map_natCast, Matrix.map_pow]

theorem nilExp_zero : nilExp (0 : Mat D L) = 1 := by
  rw [← sub_eq_zero, nilExp_sub_one]; simp

theorem exists_cg_ex (w : Pm L) (c : Bracket D L) (m : ℤ) :
    ∃ K : ℤ, ∀ y, IsNilpotent (ad c y) → Dv w K y → Cg w m (ex c y) := by
  obtain ⟨Q, hQ⟩ := exists_ls w c
  obtain ⟨K, hK⟩ := (ct_id (w := w) (D := D)).exp 0 m
  refine ⟨K + Q, fun y hy h => ?_⟩
  have := hK (ad c y) (by rw [sub_zero]; exact ((hQ Q le_rfl).adm h).mono (by omega))
  simp only [nilExp_zero] at this
  rwa [Cg, coe_ex hy]

end Ct

/-! ### The grading -/

section Gr
variable {S : RSys} {D : ℕ} {L : Type} [Field L] [NumberField L] {c : Bracket D L}
  (R : RFr S c) (w : Pm L) (s : Fin S.r → Lˣ)

/-- The order of `s` on the weight of `a`. -/
def dg0 (a : S.Ix) : ℤ := ou w (tor s a)

theorem dg0_add {a b d : S.Ix} (h : S.wt d = S.wt a + S.wt b) : dg0 w s d = dg0 w s a + dg0 w s b := by
  rw [dg0, dg0, dg0, RFr.tor, RFr.tor, RFr.tor, h, mono_add, ou_mul]

/-- All weights of `y` have order at least `m` at `s`. -/
def Gr (m : ℤ) (y : Vec D L) : Prop := ∀ a, R.co a y ≠ 0 → m ≤ dg0 w s a

variable {R w s} {m m' : ℤ} {x y : Vec D L}

theorem gr_zero : Gr R w s m 0 := fun a h => absurd (map_zero _) h

theorem gr_v (a : S.Ix) : Gr R w s (dg0 w s a) (R.v a) := fun b h => by
  by_cases e : b = a
  · rw [e]
  · simp [e] at h

theorem Gr.add (h : Gr R w s m x) (h' : Gr R w s m y) : Gr R w s m (x + y) := fun a ha => by
  by_cases e : R.co a x = 0
  · exact h' a (by rwa [map_add, e, zero_add] at ha)
  · exact h a e

theorem Gr.smul (h : Gr R w s m x) (r : L) : Gr R w s m (r • x) := fun a ha =>
  h a fun e => ha (by rw [map_smul, e, smul_zero])

theorem Gr.mono (h : Gr R w s m x) (hm : m' ≤ m) : Gr R w s m' x := fun a ha => hm.trans (h a ha)

theorem gr_sum {ι : Type} (t : Finset ι) {f : ι → Vec D L} (h : ∀ i ∈ t, Gr R w s m (f i)) :
    Gr R w s m (∑ i ∈ t, f i) :=
  sum_induction f (Gr R w s m) (fun _ _ => Gr.add) gr_zero h

theorem Gr.T (h : Gr R w s m x) (z : Fin S.r → Lˣ) : Gr R w s m ((R.T z : Mat D L) *ᵥ x) :=
  fun a ha => h a fun e => ha (by rw [coe_T, R.co_dg, e, mul_zero])

theorem Gr.br (hc : IsSemisimple c) (h : Gr R w s m x) (h' : Gr R w s m' y) :
    Gr R w s (m + m') (br c x y) := fun d hd => by
  by_contra hlt
  refine hd ?_
  rw [← R.sum_co x, ← R.sum_co y]
  change R.co d (brL c _ _) = 0
  simp only [map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun b _ => sum_eq_zero fun a _ => ?_
  by_cases ha : R.co a x = 0
  · simp [ha]
  by_cases hb : R.co b y = 0
  · simp [hb]
  have := R.co_br_eq_zero hc (a := a) (b := b) (d := d) fun e => hlt (by
    rw [dg0_add w s e]; exact add_le_add (h a ha) (h' b hb))
  simp only [map_smul, LinearMap.smul_apply]
  change _ • _ • R.co d (ThinPart.br c _ _) = 0
  rw [this, smul_zero, smul_zero]

theorem Gr.nil (hc : IsSemisimple c) (h : Gr R w s 1 y) : IsNilpotent (ad c y) := by
  have key : ∀ (a : S.Ix) (n : ℕ), Gr R w s (dg0 w s a + n) ((ad c y ^ n) *ᵥ R.v a) :=
    fun a n => by
      induction n with
      | zero => simpa using gr_v a
      | succ n ih =>
        rw [pow_succ', ← mulVec_mulVec, ad_mulVec]
        exact (h.br hc ih).mono (by push_cast; omega)
  set B : ℤ := ∑ a : S.Ix, |dg0 w s a|
  have hB : ∀ a : S.Ix, |dg0 w s a| ≤ B := fun a =>
    single_le_sum (f := fun a => |dg0 w s a|) (fun _ _ => abs_nonneg _) (mem_univ a)
  refine ⟨2 * B.toNat + 1, R.mat_ext fun a => R.toDBas.ext fun b => ?_⟩
  rw [zero_mulVec, map_zero]
  by_contra hb
  have := key a (2 * B.toNat + 1) b hb
  have := abs_le.1 (hB a); have := abs_le.1 (hB b)
  push_cast at *; omega

/-- Contraction. -/
theorem Gr.exists_contr (h : Gr R w s 1 y) (K : ℤ) :
    ∃ N : ℕ, Dv w K ((R.T (s ^ N) : Mat D L) *ᵥ y) := by
  obtain ⟨l, hl⟩ := exists_fb R
  obtain ⟨l', hl'⟩ := exists_bd fun a => R.co a y
  refine ⟨(K + 2 * l + l').toNat, ?_⟩
  rw [coe_T, R.dg_mulVec]
  refine dv_sum _ fun a _ => ?_
  by_cases ha : R.co a y = 0
  · rw [ha, mul_zero, zero_smul]; exact dv_zero
  have h1 := h a ha
  have h2 : ou w (tor (s ^ (K + 2 * l + l').toNat) a) = (K + 2 * l + l').toNat * dg0 w s a := by
    rw [RFr.tor, ← zpow_natCast, mono_zpow, ou_zpow]; rfl
  have h3 := le_mul_of_one_le_right (Int.natCast_nonneg (K + 2 * l + l').toNat) h1
  have h4 := Int.self_le_toNat (K + 2 * l + l')
  exact Dv.smul' ((dp_ou w _).mul (hl' w a)) (hl w a).1 (by rw [h2]; omega)

end Gr

/-! ### The Galois action -/

section Gal
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L] {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)
  {w : Pm L} {t : Fin G.S.r → L} {h : Vec D k}

theorem ev_π (hh : algebraMap k L ∘ h = G.R.cart t) (σ : L ≃ₐ[k] L) (i : Fin G.S.m) :
    σ (G.S.ev t i) = G.S.ev t (G.π σ i) := by
  have h1 : G.R.cart t = G.R.cart (RSys.act (G.π σ) fun j => σ (t j)) := by
    refine Eq.trans ?_ ((G.tr σ).map_cart_eq G.ss G.ss t)
    rw [GTor.tr_f, ← hh, gal_fix]
  rw [congrArg (fun u => G.S.ev u (G.π σ i)) (G.R.cart_injective h1), (G.isAut σ).ev_act]
  simp [RSys.ev_apply]

theorem inv_mem_dec {σ : L ≃ₐ[k] L} (hσ : σ ∈ dec k w) : σ⁻¹ ∈ dec k w := by
  rw [mem_dec]
  conv_lhs => rw [← mem_dec.1 hσ]
  rw [← mv_mul, inv_mul_cancel, mv_one]

/-- The trace of a coweight over the decomposition group. -/
def dtr (w : Pm L) (l : Fin G.S.r → ℤ) (i : Fin G.S.m) : ℤ :=
  ∑ σ ∈ dec k w, G.S.ev l ((G.π σ).symm i)

theorem exists_dtr (hh : algebraMap k L ∘ h = G.R.cart t) {μ : L}
    (hμ : ((ad c h).map (algebraMap k L)).charpoly.IsRoot μ)
    (h0 : ∑ σ ∈ dec k w, σ μ ≠ 0) : ∃ l i, dtr G w l i ≠ 0 := by
  rw [← ad_map, hh, RFr.ad_cart] at hμ
  obtain ⟨a, rfl⟩ := G.R.exists_eq_of_isRoot hμ
  rcases a with j | i
  · simp [RSys.evI] at h0
  change ∑ σ ∈ dec k w, σ (G.S.ev t i) ≠ 0 at h0
  simp only [ev_π G hh] at h0
  have h1 : ∑ σ ∈ dec k w, G.S.ev t ((G.π σ).symm i) ≠ 0 := by
    rwa [sum_nbij' (·⁻¹) (·⁻¹) (fun _ => inv_mem_dec) (fun _ => inv_mem_dec) (by simp) (by simp)
      (g := fun σ => G.S.ev t (G.π σ i)) fun σ _ => by rw [map_inv]; rfl]
  by_contra! hn
  refine h1 ?_
  have h2 : ∀ l, ∑ σ ∈ dec k w, (G.S.A ((G.π σ).symm i) l : L) = 0 := fun l => by
    have := hn (Pi.single l 1) i
    have e : ∀ j, G.S.ev (Pi.single l 1 : Fin G.S.r → ℤ) j = G.S.A j l := fun j => by
      simp [RSys.ev_apply, Pi.single_apply]
    simp only [dtr, e] at this
    exact_mod_cast this
  simp only [RSys.ev_apply]
  rw [sum_comm]
  exact sum_eq_zero fun l _ => by rw [← sum_mul, h2, zero_mul]

/-- A rational point of the torus supported on the orbit of `w`. -/
theorem exists_su (w : Pm L) (l : Fin G.S.r → ℤ) {N : ℕ} (hN : 0 < N) :
    ∃ (s : Fin G.S.r → Lˣ) (e : ℤ), G.Rat' s ∧ 0 < e ∧
      (∀ i, G.S.ev (dvOf s w) i = e * dtr G w l i) ∧
      ∀ w', ¬ Orb k w w' → ∀ i, mono s (G.S.A i) ∈ unG {w'} N := by
  classical
  obtain ⟨a, ha, haw, hoff⟩ := exists_gen w
  obtain ⟨n, hn, hu⟩ := exists_pow_unG ha hN
  set u := Units.mk0 (a : L) (by simpa using ha) ^ n with hudef
  have hu0 : 0 < ou w u := by
    have h1 := ord_coe_pos ha haw
    rw [hudef, ou, Units.val_pow_eq_pow_val, Units.val_mk0, ord_pow (by simpa using ha)]
    positivity
  refine ⟨nrm G (cw u l), ou w u, rat'_nrm G _, hu0, fun i => ?_, fun w' hw' i => ?_⟩
  · rw [ev_nrm, dtr, mul_sum, ← sum_subset (subset_univ (dec k w))]
    · refine sum_congr rfl fun σ hσ => ?_
      obtain ⟨i, rfl⟩ := (G.π σ).surjective i
      have := ev_tw G σ (cw u l) w i
      rw [mem_dec.1 hσ] at this
      rw [this, ev_cw, Equiv.symm_apply_apply]
    · intro σ _ hσ
      obtain ⟨i, rfl⟩ := (G.π σ).surjective i
      have := ev_tw G σ (cw u l) (mv σ⁻¹ w) i
      rw [mv_inv_mv] at this
      rw [this, ev_cw, (hu _ (hoff _ fun e => hσ (inv_inv σ ▸ inv_mem_dec (mem_dec.2 e)))).1,
        zero_mul]
  · rw [nrm, mono_prod]
    refine prod_mem fun σ _ => ?_
    have hne : mv σ⁻¹ w' ≠ w := fun e => hw' ⟨σ, by rw [← e, mv_inv_mv]⟩
    obtain ⟨h1, h2⟩ := zpow_mem hu (G.S.A ((G.π σ).symm i) ⬝ᵥ l) _ (hoff _ hne)
    intro w'' hw''
    rw [Set.mem_singleton_iff] at hw''
    subst hw''
    rw [monoM_tw', mono_cw]
    have h3 := ord_mv σ (mv σ⁻¹ w'') ((u ^ (G.S.A ((G.π σ).symm i) ⬝ᵥ l) : Lˣ) : L)
    have h4 := (dp_mv σ (mv σ⁻¹ w'') _ _).2 h2
    have h5 := ord_mv σ (mv σ⁻¹ w'') (N : L)
    rw [mv_inv_mv] at h3 h4 h5
    rw [map_natCast] at h5
    rw [map_sub, map_one] at h4
    exact ⟨h3.trans h1, h5 ▸ h4⟩

theorem gv_e (σ : L ≃ₐ[k] L) (i : Fin G.S.m) :
    ∃ u : L, gv σ (G.R.e i) = u • G.R.e (G.π σ i) :=
  let ⟨u, _, e⟩ := (G.tr σ).rt_spec i; ⟨u, e⟩

theorem exists_dsum_ne (w : Pm L) (i : Fin G.S.m) :
    ∃ r : L, dsum (k := k) w (r • G.R.e i) ≠ 0 := by
  classical
  by_contra! h0
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (G.R.e_ne_zero i)
  obtain ⟨φ, hφ'⟩ : ∃ φ : dec k w → L →* L, ∀ σ x, φ σ x = σ.1 x :=
    ⟨fun σ => (σ.1 : L →* L), fun _ _ => rfl⟩
  have hφ : Function.Injective φ := fun σ τ e => Subtype.ext (AlgEquiv.ext fun x => by
    rw [← hφ', ← hφ', e])
  have hli := (linearIndependent_monoidHom L L).comp φ hφ
  have := Fintype.linearIndependent_iff.1 hli (fun σ => σ.1 (G.R.e i b)) (funext fun x => by
    have h2 := congrFun (h0 x) b
    rw [dsum, Finset.sum_apply, ← sum_coe_sort] at h2
    rw [Finset.sum_apply]; refine Eq.trans ?_ h2
    refine sum_congr rfl fun σ _ => ?_
    change σ.1 (G.R.e i b) * φ σ x = σ.1 (x * G.R.e i b)
    rw [hφ', map_mul, mul_comm]) ⟨1, one_mem_dec w⟩
  exact hb this

variable {G} {s : Fin G.S.r → Lˣ}

/-- A nonzero vector of positive weights fixed by the decomposition group. -/
theorem exists_pos (hs : G.Rat' s) {i : Fin G.S.m} (hi : G.S.ev (dvOf s w) i ≠ 0) :
    ∃ y, y ≠ 0 ∧ Gr G.R w s 1 y ∧ Fx (k := k) w y := by
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ G.S.ev (dvOf s w) i := by
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact ⟨G.S.neg i, by rw [RSys.ev_neg]; omega⟩
    · exact ⟨i, hi⟩
  obtain ⟨r, hr⟩ := exists_dsum_ne G w i
  refine ⟨_, hr, gr_sum _ fun σ hσ => ?_, fx_dsum w _⟩
  obtain ⟨u, hu⟩ := gv_e G σ i
  rw [gv_smul, hu]
  refine ((gr_v (.inr (G.π σ i))).mono ?_).smul _ |>.smul _
  have := ev_tw G σ s w i
  rw [mem_dec.1 hσ, (G.tw_eq_iff σ s).2 (hs σ), ev_dvOf] at this
  change 1 ≤ ou w (mono s (G.S.A (G.π σ i)))
  omega

theorem gv_T (σ : L ≃ₐ[k] L) (z : Fin G.S.r → Lˣ) (y : Vec D L) :
    gv σ ((G.R.T z : Mat D L) *ᵥ y) = (G.R.T (G.tw σ z) : Mat D L) *ᵥ gv σ y := by
  rw [← G.map_T]; exact (map_mulVec' (σ : L →+* L) _ _).symm

theorem fx_T (hs : G.Rat' s) {y : Vec D L} (hy : Fx (k := k) w y) (n : ℕ) :
    Fx (k := k) w ((G.R.T (s ^ n) : Mat D L) *ᵥ y) := fun σ hσ => by
  have : G.tw σ (s ^ n) = s ^ n := G.R.T_injective (by
    rw [← gl_T, map_pow, map_pow, gl_T, (G.tw_eq_iff σ s).2 (hs σ)])
  rw [gv_T, this, hy σ hσ]

theorem fm_ex {y : Vec D L} (hy : Fx (k := k) w y)
    (hn : IsNilpotent (ad (c.map (algebraMap k L)) y)) :
    Fm (k := k) w (ex (c.map (algebraMap k L)) y) := fun σ hσ => Units.ext (by
  rw [coe_bc, coe_ex hn]
  have e : (ad (c.map (algebraMap k L)) y).map (σ : L →+* L) = ad (c.map (algebraMap k L)) y := by
    have := ad_map (c := c.map (algebraMap k L)) (σ.toRingEquiv : L →+* L) y
    rw [gal_bracket σ c, show (σ.toRingEquiv : L →+* L) ∘ y = y from hy σ hσ] at this
    exact this.symm
  rw [nilExp_map, e])

/-- **Expansion.** -/
theorem ex_mem_clo {H : Subgroup (Mat D L)ˣ} {m : ℤ}
    (ho : ∀ g ∈ autGroup (c.map (algebraMap k L)), Fm (k := k) w g → Cg w m g → g ∈ clo w H)
    (hs : G.Rat' s) (hn : ∀ h ∈ H, G.R.T s * h * (G.R.T s)⁻¹ ∈ H)
    (hn' : ∀ h ∈ H, (G.R.T s)⁻¹ * h * G.R.T s ∈ H) {y : Vec D L} (hy : Gr G.R w s 1 y)
    (hf : Fx (k := k) w y) : ex (c.map (algebraMap k L)) y ∈ clo w H := by
  obtain ⟨K, hK⟩ := exists_cg_ex w (c.map (algebraMap k L)) m
  obtain ⟨N, hN⟩ := hy.exists_contr K
  have hN' : G.R.T s ∈ Subgroup.normalizer (clo w H : Set (Mat D L)ˣ) := fun g => by
    refine ⟨conj_mem_clo hn, fun h => ?_⟩
    have := conj_mem_clo (s := (G.R.T s)⁻¹) (by simpa using hn') h
    rwa [show (G.R.T s)⁻¹ * (G.R.T s * g * (G.R.T s)⁻¹) * (G.R.T s)⁻¹⁻¹ = g by group] at this
  have h1 := (hy.T (s ^ N)).nil G.ss
  have h2 := ho _ (ex_mem G.ss h1) (fm_ex (fx_T hs hf N) h1) (hK _ h1 hN)
  rw [← conj_ex (G.R.T_mem G.ss _) (hy.nil G.ss), map_pow] at h2
  exact (Subgroup.mem_normalizer_iff.1 (pow_mem hN' N) _).2 h2

end Gal

end

end Shared.Exp
