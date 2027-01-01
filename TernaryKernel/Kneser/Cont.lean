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

public import TernaryKernel.Kneser.Base

/-! # Continuity of the constructions -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib Filter Topology
open scoped Matrix

/-! ### Levels -/

/-- `G_V(n)`. -/
def lev (Z : Setup) (V : Finset Place) (n : ℕ) : Subgroup Z.G := ⨅ v ∈ V, (Ksub v Z n).comap (Z.toLoc v)

variable {Z : Setup}

theorem mem_lev {V : Finset Place} {n : ℕ} {g : Z.G} : g ∈ lev Z V n ↔ DeepOn Z V n g := by
  simp only [lev, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl

theorem deep_mono {V : Finset Place} {m n : ℕ} {g : Z.G} (h : m ≤ n) (hg : DeepOn Z V n g) :
    DeepOn Z V m g := fun v hv ↦ LDp.mono (hg v hv) (Int.ofNat_le.2 h)

theorem Dp.mono {V : Finset Place} {m n : ℕ} {x : Z.K} (h : m ≤ n) (hx : Dp V n x) : Dp V m x :=
  fun v hv ↦ ⟨VDeep.mono (hx v hv).1 (Int.ofNat_le.2 h), VDeep.mono (hx v hv).2 (Int.ofNat_le.2 h)⟩

theorem inK_iff_entry {v : Place} (hv : v ≠ Z.p) {n : ℕ} {g : Z.G} :
    Z.InK v n (Z.toLoc v g) ↔ ∀ i j, VDeep v n ((mat g - 1) i j).re ∧
      VDeep v n ((mat g - 1) i j).im := by
  have : (mat g - 1).map (Z.loc v) = Z.lval (Z.toLoc v g) - 1 := by
    rw [lval_toLoc hv, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
  rw [Setup.InK, ← this]; simp [Setup.InOv]

/-- Neighbourhoods of `g₀`. -/
def nb (V : Finset Place) (g₀ : Z.G) : Filter Z.G := flt fun n g ↦ DeepOn Z V n (g₀⁻¹ * g)

theorem eventually_nb {V : Finset Place} {g₀ : Z.G} {P : Z.G → Prop} :
    (∀ᶠ g in nb V g₀, P g) ↔ ∃ n, ∀ g, DeepOn Z V n (g₀⁻¹ * g) → P g :=
  eventually_flt (D := fun n g ↦ DeepOn Z V n (g₀⁻¹ * g)) fun _ _ _ h ↦ deep_mono h

/-! ### The construction on matrices -/

/-- `lift z`. -/
def LG (z : Vec Z) (hz : nv z = 1) (h : np z ≠ 0) : Z.G := toSU (lf (im z) z) (inSU_lf hz h)

theorem av_LG {z : Vec Z} (hz : nv z = 1) (h : np z ≠ 0) : av (LG z hz h) e0 = z := lf_e0 _ _

theorem nv_col (g : Z.G) : nv (av g e0) = 1 := by rw [nv_av, nv_e0]

theorem im_inv (k : Z.G) : im (av k⁻¹ e0) = im (av k e0) := by rw [im, im, n2_eq, n2_eq, np_inv]

/-- `k = lift(z) lift(z₀)⁻¹ k₀`. -/
def km (k₀ : Z.G) (m : Z.K) (z : Vec Z) : M3 Z.K :=
  lf m z * ((lf (im (av k₀ e0)) (av k₀ e0)).adjugate * mat k₀)

/-- `s = move(k⁻¹ e₀, k⁻¹ y)`. -/
def sm (K : M3 Z.K) (m : Z.K) (y : Vec Z) : M3 Z.K :=
  mv m (K.adjugate *ᵥ e0) (K.adjugate *ᵥ y)

/-- `(k s k⁻¹)⁻¹ g`. -/
def rm (K S G : M3 Z.K) : M3 Z.K := (K * S * K.adjugate).adjugate * G

theorem km_self (k₀ : Z.G) (h : np (av k₀ e0) ≠ 0) :
    km k₀ (im (av k₀ e0)) (av k₀ e0) = mat k₀ := by
  have := mat_mul_inv (LG _ (nv_col k₀) h)
  rw [km, ← mul_assoc, show lf (im (av k₀ e0)) (av k₀ e0) *
    (lf (im (av k₀ e0)) (av k₀ e0)).adjugate = 1 from this, one_mul]

theorem zero_eq {k : Z.G} {y : Vec Z} (h : hh (av k e0) (e0 - y) = 0) :
    av k⁻¹ e0 0 = av k⁻¹ y 0 := by
  rw [hh_sub_r, sub_eq_zero] at h
  rw [← hh_e0 (av k⁻¹ e0), ← hh_e0 (av k⁻¹ y), hh_av_inv, hh_av_inv, hh_swap, h, ← hh_swap]

theorem av_sand {a b c : Z.G} (h : av c e0 = av b e0) : av (a * (b⁻¹ * c)) e0 = av a e0 := by
  rw [av_mul, av_mul, h, av_inv]

theorem exists_k (k₀ : Z.G) (h₀ : np (av k₀ e0) ≠ 0) {z : Vec Z} (hz : nv z = 1)
    (h : np z ≠ 0) : ∃ k : Z.G, mat k = km k₀ (im z) z ∧ av k e0 = z :=
  ⟨LG z hz h * ((LG _ (nv_col k₀) h₀)⁻¹ * k₀), by
    rw [mat_mul, mat_mul, mat_inv]; rfl,
    (av_sand (av_LG (nv_col k₀) h₀).symm).trans (av_LG hz h)⟩

theorem sm_eq (k : Z.G) (y : Vec Z) :
    sm (mat k) (im (av k e0)) y = mv (im (av k⁻¹ e0)) (av k⁻¹ e0) (av k⁻¹ y) := by
  rw [im_inv]; rfl

theorem exists_mv {x y : Vec Z} (h : np x ≠ 0) (h0 : x 0 = y 0) (hn : nv x = nv y) :
    ∃ s : Z.G, mat s = mv (im x) x y ∧ InH (mat s) ∧ av s x = y :=
  ⟨toSU _ (mv_spec h h0 hn).1.1, rfl, (mv_spec h h0 hn).1.2, (mv_spec h h0 hn).2⟩

theorem exists_s (k : Z.G) (h : np (av k e0) ≠ 0) {y : Vec Z} (hy : nv y = 1)
    (ho : hh (av k e0) (e0 - y) = 0) : ∃ s : Z.G, mat s = sm (mat k) (im (av k e0)) y ∧
      InH (mat s) ∧ av (k * s * k⁻¹) e0 = y := by
  have h' : np (av k⁻¹ e0) ≠ 0 := by rwa [np_inv]
  obtain ⟨s, h1, h2, h3⟩ := exists_mv h' (zero_eq ho) (by rw [nv_av, nv_av, nv_e0, hy])
  exact ⟨s, h1.trans (sm_eq k y).symm, h2, by rw [av_mul, av_mul, h3, av_inv']⟩

theorem mat_rm (k s g : Z.G) : mat ((k * s * k⁻¹)⁻¹ * g) = rm (mat k) (mat s) (mat g) := rfl

theorem inH_of_eq {a g : Z.G} (h : av a e0 = av g e0) : InH (mat (a⁻¹ * g)) :=
  inH_of_av (by rw [av_mul, ← h, av_inv])

/-- The algebraic step. -/
theorem step (k₀ g : Z.G) (h₀ : np (av k₀ e0) ≠ 0) {z : Vec Z} (hz : nv z = 1) (h : np z ≠ 0)
    (ho : hh z (e0 - av g e0) = 0) : ∃ k s : Z.G, mat k = km k₀ (im z) z ∧
      mat s = sm (mat k) (im z) (av g e0) ∧ InH (mat s) ∧
      mat ((k * s * k⁻¹)⁻¹ * g) = rm (mat k) (mat s) (mat g) ∧
      InH (mat ((k * s * k⁻¹)⁻¹ * g)) := by
  obtain ⟨k, hkm, rfl⟩ := exists_k k₀ h₀ hz h
  obtain ⟨s, h1, h2, h3⟩ := exists_s k h (nv_col g) ho
  exact ⟨k, s, hkm, h1, h2, mat_rm k s g, inH_of_eq h3⟩

theorem eq_of_av {a b : Z.G} (ha : InH (mat a)) (hb : InH (mat b)) {x : Vec Z} (hx : np x ≠ 0)
    (h : av a x = av b x) : a = b := by
  apply mat_inj
  unfold av at h
  rw [← Form.vec_eta x] at h
  exact (isH_mat ha).unique (isH_mat hb) (im_mul hx) (congrFun h 1) (congrFun h 2)

theorem sm_self {k s : Z.G} (H : Gen k s) :
    sm (mat k) (im (av k e0)) (av (k * s * k⁻¹) e0) = mat s := by
  obtain ⟨t, h1, h2, h3⟩ := exists_s k H.hnp (nv_col _) (hh_conj k H.hH)
  simp only [av_mul] at h3
  have h4 := congrArg (av k⁻¹) h3
  rw [av_inv, av_inv] at h4
  rw [← h1, eq_of_av h2 H.hH (by rw [np_inv]; exact H.hnp) h4]

/-! ### Continuity -/

section C
variable [Pl] {X : Type} [TopologicalSpace X]

theorem c_mat {A : X → M3 Z.K} (h : ∀ i j, Continuous fun x ↦ A x i j) : Continuous A :=
  continuous_matrix h

theorem c_blk {p q r s : X → Z.K} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hs : Continuous s) : Continuous fun x ↦ blk (p x) (q x) (r x) (s x) :=
  c_mat fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [blk] <;> fun_prop

theorem c_top {p q r s : X → Z.K} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hs : Continuous s) : Continuous fun x ↦ top (p x) (q x) (r x) (s x) 1 :=
  c_mat fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [top] <;> fun_prop

theorem c_lf {m : X → Z.K} {z : X → Vec Z} (hm : Continuous m) (hz : Continuous z) :
    Continuous fun x ↦ lf (m x) (z x) := by
  have h0 := (continuous_apply 0).comp hz
  have h1 := (continuous_apply 1).comp hz
  have h2 := (continuous_apply 2).comp hz
  exact c_mat fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [lf, Form.lift, Form.nm] <;> fun_prop

theorem c_mv {m : X → Z.K} {z y : X → Vec Z} (hm : Continuous m) (hz : Continuous z)
    (hy : Continuous y) : Continuous fun x ↦ mv (m x) (z x) (y x) := by
  have h1 := (continuous_apply 1).comp hz
  have h2 := (continuous_apply 2).comp hz
  have h3 := (continuous_apply 1).comp hy
  have h4 := (continuous_apply 2).comp hy
  unfold mv Form.move
  simp only [frm_τ, frm_b₁, frm_b₂]
  apply c_blk <;> fun_prop

theorem c_hh {z y : X → Vec Z} (hz : Continuous z) (hy : Continuous y) :
    Continuous fun x ↦ hh (z x) (y x) := by
  simp only [hh, Form.h, frm_τ, frm_b₁, frm_b₂]; fun_prop

theorem c_n2 {z : X → Vec Z} (hz : Continuous z) :
    Continuous fun x ↦ (Fz Z).n2 (z x 1) (z x 2) := by
  simp only [Form.n2, Form.nm, frm_τ, frm_b₁, frm_b₂]; fun_prop

theorem c_pr {d y : X → Vec Z} (hd : Continuous d) (hy : Continuous y) :
    Continuous fun x ↦ pr (d x) (y x) :=
  ((c_hh hd hd).smul hy).sub ((c_hh hy hd).smul hd)

theorem c_f1 (d₀ z₀ : Vec Z) {d : X → Vec Z} (hd : Continuous d) :
    Continuous fun x ↦ f1 d₀ z₀ (d x) := (continuous_const (y := (hh d₀ d₀)⁻¹)).smul (c_pr hd (continuous_const (y := z₀)))

theorem c_f2 (d₀ z₀ w₀ : Vec Z) {d : X → Vec Z} (hd : Continuous d) :
    Continuous fun x ↦ f2 d₀ z₀ w₀ (d x) :=
  (continuous_const (y := (hh d₀ d₀)⁻¹)).smul
    (c_pr (c_f1 d₀ z₀ hd) (c_pr hd (continuous_const (y := w₀))))

theorem c_cmb {a b : X → Vec Z} {c : X → Z.K × Z.K} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous fun x ↦ cmb (a x) (b x) (c x) :=
  (hc.fst.smul ha).add (hc.snd.smul hb)

theorem c_km (k₀ : Z.G) {m : X → Z.K} {z : X → Vec Z} (hm : Continuous m) (hz : Continuous z) :
    Continuous fun x ↦ km k₀ (m x) (z x) := (c_lf hm hz).matrix_mul continuous_const

theorem c_sm {K : X → M3 Z.K} {m : X → Z.K} {y : X → Vec Z} (hK : Continuous K)
    (hm : Continuous m) (hy : Continuous y) : Continuous fun x ↦ sm (K x) (m x) (y x) :=
  c_mv hm (hK.matrix_adjugate.matrix_mulVec continuous_const)
    (hK.matrix_adjugate.matrix_mulVec hy)

theorem c_rm {K S G : X → M3 Z.K} (hK : Continuous K) (hS : Continuous S) (hG : Continuous G) :
    Continuous fun x ↦ rm (K x) (S x) (G x) :=
  ((hK.matrix_mul hS).matrix_mul hK.matrix_adjugate).matrix_adjugate.matrix_mul hG

theorem c_cs_sn (c : ℕ) : Continuous (fun t : Z.K ↦ cs c (tr t)) ∧
    Continuous fun t : Z.K ↦ sn c (tr t) := by
  have ht : Continuous (tr : Z.K → Z.K) := by unfold tr; fun_prop
  have hd : Continuous fun t : Z.K ↦ (den c (tr t))⁻¹ :=
    Continuous.inv₀ (by unfold den; fun_prop) (den_tr_ne c)
  exact ⟨Continuous.mul (by fun_prop) hd, Continuous.mul (by fun_prop) hd⟩

theorem c_kb : Continuous (kb : Z.K → M3 Z.K) := by
  obtain ⟨a, b⟩ := c_cs_sn (Z := Z) Z.b₁
  exact c_top a (continuous_const.mul b).neg b a

theorem c_sb : Continuous (sb : Z.K → M3 Z.K) := by
  obtain ⟨a, b⟩ := c_cs_sn (Z := Z) Z.δ
  have : Continuous (mu : Z.K → Z.K) := a.add (continuous_const.mul b)
  exact c_blk this continuous_const continuous_const (c_cj this)

/-! ### Filters and the topology -/

variable {Y : Type} {l : Filter Y}

theorem tendsto_mat {f : Y → M3 Z.K} {A : M3 Z.K}
    (h : ∀ i j, Tendsto (fun y ↦ f y i j) l (𝓝 (A i j))) : Tendsto f l (𝓝 A) :=
  tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 (h i)

theorem tendsto_nb (hp : Z.p ∉ Pl.V) (g₀ : Z.G) : Tendsto mat (nb Pl.V g₀) (𝓝 (mat g₀)) := by
  have h1 : Tendsto (fun g ↦ mat (g₀⁻¹ * g)) (nb Pl.V g₀) (𝓝 (1 : M3 Z.K)) :=
    tendsto_mat fun i j ↦ tendsto_of_dp fun n ↦ (flt_le n).mono fun g hg v hv ↦
      (inK_iff_entry (v := v) (fun e ↦ hp (e ▸ hv))).1 (hg v hv) i j
  have := ((continuous_const (y := mat g₀)).matrix_mul continuous_id).tendsto _ |>.comp h1
  simpa [Function.comp_def, ← mul_assoc, mat_mul_inv] using this

theorem eventually_deep {f : Y → Z.G} (hf : Tendsto (fun y ↦ mat (f y)) l (𝓝 1)) (n : ℕ) :
    ∀ᶠ y in l, DeepOn Z Pl.V n (f y) := by
  have : ∀ᶠ y in l, ∀ i j, Dp Pl.V n (mat (f y) i j - (1 : M3 Z.K) i j) :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      ((continuous_id.matrix_elem i j).tendsto _ |>.comp hf).eventually (eventually_dp n _)
  refine this.mono fun y hy v hv ↦ ?_
  by_cases e : v = Z.p
  · subst e; exact inK_p n _
  · exact (inK_iff_entry e).2 fun i j ↦ hy i j v hv

theorem eventually_deep' {f : Y → Z.G} {A : Y → M3 Z.K} (e : ∀ y, mat (f y) = A y)
    (hf : Tendsto A l (𝓝 1)) (n : ℕ) : ∀ᶠ y in l, DeepOn Z Pl.V n (f y) :=
  eventually_deep (by rwa [show (fun y ↦ mat (f y)) = A from funext e]) n

/-- A nonzero element stays nonzero nearby. -/
theorem eventually_ne' (hV : Pl.V.Nonempty) {f : Y → Z.K} {x₀ : Z.K} (hf : Tendsto f l (𝓝 x₀))
    (h : x₀ ≠ 0) : ∀ᶠ y in l, f y ≠ 0 := by
  obtain ⟨v, hv⟩ := hV
  have h0 : ((nq x₀ : ℚ) : Kv v) ≠ 0 := Rat.cast_ne_zero.2 (nq_ne h)
  exact ((tendsto_nq hv hf).eventually_ne h0).mono fun y hy e ↦ hy (by rw [e]; simp [nq])

theorem eventually_ne_vec (hV : Pl.V.Nonempty) {f : Y → Vec Z} {x₀ : Vec Z}
    (hf : Tendsto f l (𝓝 x₀)) (h : x₀ ≠ 0) : ∀ᶠ y in l, f y ≠ 0 :=
  (eventually_ne' hV ((c_hh continuous_id' continuous_id').tendsto _ |>.comp hf) (hh_ne h)).mono
    fun y hy e ↦ hy (by simp [e, hh, Form.h])

end C

end

end TorusLib.Kn
