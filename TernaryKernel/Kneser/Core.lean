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

public import TernaryKernel.Kneser.Cont
public import TernaryKernel.Core.KneserSpec

/-! # Kneser's induction -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib Filter Topology
open scoped Matrix

variable {Z : Setup}

/-- `e₀ - g e₀`. -/
def dd (G : M3 Z.K) : Vec Z := e0 - G *ᵥ e0

/-- The pivot attached to `G` and coordinates `c`. -/
def zz (k₀ s₀ : Z.G) (G : M3 Z.K) (c : Z.K × Z.K) : Vec Z :=
  cmb (f1 (dd (mat (k₀ * s₀ * k₀⁻¹))) (av k₀ e0) (dd G))
    (f2 (dd (mat (k₀ * s₀ * k₀⁻¹))) (av k₀ e0) e2 (dd G)) c

theorem zz_self {k s : Z.G} (H : Gen k s) : zz k s (mat (k * s * k⁻¹)) (1, 0) = av k e0 := by
  have h : hh (av k e0) (dd (mat (k * s * k⁻¹))) = 0 := hh_conj k H.hH
  rw [zz, f1_self (d₀ := dd (mat (k * s * k⁻¹))) H.hd h, cmb]; simp

/-- The three matrices of the decomposition, the first two relative to the base point. -/
def tri (k₀ s₀ : Z.G) (G : M3 Z.K) (z : Vec Z) (m : Z.K) : M3 Z.K × M3 Z.K × M3 Z.K :=
  (mat k₀⁻¹ * km k₀ m z, mat s₀⁻¹ * sm (km k₀ m z) m (G *ᵥ e0),
    rm (km k₀ m z) (sm (km k₀ m z) m (G *ᵥ e0)) G)

theorem tri_self {k s : Z.G} (H : Gen k s) :
    tri k s (mat (k * s * k⁻¹)) (av k e0) (im (av k e0)) = (1, 1, 1) := by
  have h : sm (mat k) (im (av k e0)) (mat (k * s * k⁻¹) *ᵥ e0) = mat s := sm_self H
  rw [tri, km_self k H.hnp, h, ← mat_rm, inv_mul_cancel, mat_one, mat_inv_mul, mat_inv_mul]

theorem deep_of_rel {V : Finset Place} {n : ℕ} {g₀ g : Z.G} (h₀ : DeepOn Z V n g₀)
    (h : DeepOn Z V n (g₀⁻¹ * g)) : DeepOn Z V n g := by
  simpa using mem_lev.1 (mul_mem (mem_lev.2 h₀) (mem_lev.2 h))

/-- All entries are deep. -/
def MD (V : Finset Place) (n : ℕ) (A : M3 Z.K) : Prop := ∀ i j, Dp V n ((A - 1) i j)

theorem deep_of_MD {V : Finset Place} {n : ℕ} {g : Z.G} (h : MD V n (mat g)) :
    DeepOn Z V n g := fun v hv ↦ by
  by_cases e : v = Z.p
  · subst e; exact inK_p n _
  · exact (inK_iff_entry e).2 fun i j ↦ h i j v hv

theorem n2_ne {z : Vec Z} (h : np z ≠ 0) : (Fz Z).n2 (z 1) (z 2) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (im_mul h)

theorem np_ne {z : Vec Z} (h : (Fz Z).n2 (z 1) (z 2) ≠ 0) : np z ≠ 0 :=
  fun h0 ↦ h (by rw [n2_eq, h0, sc_zero])

theorem e2_ne : (e2 : Vec Z) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2 : (1 : Z.K) = 0)

section C
variable [Pl] {X Y : Type} [TopologicalSpace X] {l : Filter Y}

theorem eventually_MD {f : Y → M3 Z.K} (hf : Tendsto f l (𝓝 1)) (n : ℕ) :
    ∀ᶠ y in l, MD Pl.V n (f y) :=
  eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    ((continuous_id.matrix_elem i j).tendsto _ |>.comp hf).eventually (eventually_dp n _)

theorem c_dd {G : X → M3 Z.K} (hG : Continuous G) : Continuous fun x ↦ dd (G x) :=
  continuous_const.sub (hG.matrix_mulVec continuous_const)

theorem c_zz (k₀ s₀ : Z.G) {G : X → M3 Z.K} {c : X → Z.K × Z.K} (hG : Continuous G)
    (hc : Continuous c) : Continuous fun x ↦ zz k₀ s₀ (G x) (c x) :=
  c_cmb (c_f1 _ _ (c_dd hG)) (c_f2 _ _ _ (c_dd hG)) hc

/-- Composition of a continuous map with a convergent family. -/
theorem tcomp {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {F : A → B} {f : Y → A}
    {a : A} (hF : Continuous F) (hf : Tendsto f l (𝓝 a)) : Tendsto (fun y ↦ F (f y)) l (𝓝 (F a)) :=
  (hF.tendsto a).comp hf

theorem c_tri (k₀ s₀ : Z.G) {G : X → M3 Z.K} {z : X → Vec Z} {m : X → Z.K} (hG : Continuous G)
    (hz : Continuous z) (hm : Continuous m) :
    Continuous fun x ↦ tri k₀ s₀ (G x) (z x) (m x) :=
  have hK := c_km k₀ hm hz
  have hS := c_sm hK hm (hG.matrix_mulVec (continuous_const (y := (e0 : Vec Z))))
  (continuous_const.matrix_mul hK).prodMk
    ((continuous_const.matrix_mul hS).prodMk (c_rm hK hS hG))

/-- A generic base point of any depth. -/
theorem exists_gen (n : ℕ) : ∃ k s : Z.G, Gen k s ∧ DeepOn Z Pl.V n k ∧ DeepOn Z Pl.V n s := by
  let N : ℕ := ∏ v ∈ Pl.V, v.prime
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ (prime_prime v).ne_zero
  have ht : Tendsto (fun j : ℕ ↦ (sc ((N : ℚ) ^ j) : Z.K)) atTop (𝓝 0) := by
    refine tendsto_of_dp fun r ↦ eventually_atTop.2 ⟨r, fun j hj v hv ↦ ⟨?_, ?_⟩⟩
    · have : v.prime ^ r ∣ N ^ j :=
        (pow_dvd_pow _ hj).trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hv) _)
      have h := (vdeep_natCast_iff (v := v) _ r).2 this
      rw [sub_zero, sc_re]; push_cast at h ⊢; exact h
    · rw [sub_zero, sc_im, Rat.cast_zero]; exact vdeep_zero r
  have h1 := eventually_deep (f := fun j : ℕ ↦ (kB (sc ((N : ℚ) ^ j)) : Z.G))
    (by simpa [Function.comp_def, kB, kb_zero] using (c_kb.tendsto 0).comp ht) n
  have h2 := eventually_deep (f := fun j : ℕ ↦ (sB (sc ((N : ℚ) ^ j)) : Z.G))
    (by simpa [Function.comp_def, sB, sb_zero] using (c_sb.tendsto 0).comp ht) n
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  exact ⟨_, _, gen_base (pow_ne_zero j (Nat.cast_ne_zero.2 hN)), hj1, hj2⟩

/-- The pivot: near the base point there is a rational vector of norm `1`, orthogonal to
`e₀ - g e₀` and near `k e₀`. -/
theorem exists_piv (hp : Z.p ∉ Pl.V) (hV : Pl.V.Nonempty) {k s : Z.G} (H : Gen k s)
    {P : Z.G → Vec Z → Prop}
    (hP : ∀ {Y : Type} {l : Filter Y} {g : Y → Z.G} {z : Y → Vec Z},
      Tendsto (fun y ↦ mat (g y)) l (𝓝 (mat (k * s * k⁻¹))) →
      Tendsto z l (𝓝 (av k e0)) → ∀ᶠ y in l, P (g y) (z y)) :
    ∀ᶠ g in nb Pl.V (k * s * k⁻¹), ∃ z : Vec Z, nv z = 1 ∧ hh z (e0 - av g e0) = 0 ∧ P g z := by
  set g₀ := k * s * k⁻¹ with hg₀
  set a : M3 Z.K → Vec Z := fun G ↦ f1 (dd (mat g₀)) (av k e0) (dd G) with ha
  set b : M3 Z.K → Vec Z := fun G ↦ f2 (dd (mat g₀)) (av k e0) e2 (dd G) with hb
  have h0 : hh (av k e0) (dd (mat g₀)) = 0 := hh_conj k H.hH
  have ha0 : a (mat g₀) = av k e0 := f1_self H.hd h0
  have hb0 : b (mat g₀) = e2 := f2_self H.hd h0 (nv_col k) H.h2 H.h2'
  have ca' : Continuous a := c_f1 _ _ (c_dd continuous_id')
  have cb' : Continuous b := c_f2 _ _ _ (c_dd continuous_id')
  let D : ℕ → Z.G × (Z.K × Z.K) → Prop := fun n q ↦
    DeepOn Z Pl.V n (g₀⁻¹ * q.1) ∧ Dp Pl.V n (q.2.1 - 1) ∧ Dp Pl.V n (q.2.2 - 0)
  have hD : ∀ m n q, m ≤ n → D n q → D m q := fun m n q h hq ↦
    ⟨deep_mono h hq.1, Dp.mono h hq.2.1, Dp.mono h hq.2.2⟩
  have t1 : Tendsto (fun q : Z.G × (Z.K × Z.K) ↦ mat q.1) (flt D) (𝓝 (mat g₀)) :=
    (tendsto_nb hp g₀).comp (tendsto_iInf.2 fun n ↦ tendsto_principal.2
      ((flt_le (D := D) n).mono fun q hq ↦ hq.1))
  have t2 : Tendsto (fun q : Z.G × (Z.K × Z.K) ↦ q.2) (flt D) (𝓝 (1, 0)) :=
    (tendsto_of_dp fun n ↦ (flt_le (D := D) n).mono fun q hq ↦ hq.2.1).prodMk_nhds
      (tendsto_of_dp fun n ↦ (flt_le (D := D) n).mono fun q hq ↦ hq.2.2)
  have t3 := ((c_zz k s continuous_fst continuous_snd).tendsto (mat g₀, (1, 0))).comp
    (t1.prodMk_nhds t2)
  rw [zz_self H] at t3
  obtain ⟨n, hn⟩ := (eventually_flt hD).1 (hP t1 t3)
  obtain ⟨m, hm⟩ := exists_quad_near Pl.V n
  have ta := (ca'.tendsto _).comp (tendsto_nb hp g₀)
  have tb := (cb'.tendsto _).comp (tendsto_nb hp g₀)
  rw [ha0] at ta
  rw [hb0] at tb
  have hA : ∀ᶠ g in nb Pl.V g₀, Dp Pl.V m (hh (a (mat g)) (a (mat g)) - 1) := by
    have := (c_hh continuous_id' continuous_id').tendsto _ |>.comp ta
    rw [hh_self, nv_col, sc_one] at this
    exact this.eventually (eventually_dp m 1)
  filter_upwards [flt_le (D := fun n g ↦ DeepOn Z Pl.V n (g₀⁻¹ * g)) n, hA,
    eventually_ne_vec hV ta (fun h ↦ H.hnp (by rw [h]; simp [np, nq])),
    eventually_ne_vec hV tb e2_ne] with g hg hA hna hnb
  obtain ⟨x, hx, hxn⟩ := hm _ _ _ δ_pos (nv_pos hna) (nv_pos hnb) fun v hv ↦ by
    have := (hA v hv).1
    rwa [hh_self, ← sc_one, ← sc_sub] at this
  refine ⟨zz k s (mat g) (ca x, cb x), (nv_cmb (hh_f2_f1 _ _ _ _) x).trans hx,
    hh_cmb (hh_f1 _ _ _) (hh_f2 _ _ _ _) _, hn (g, (ca x, cb x)) ⟨hg, fun v hv ↦ ?_,
      fun v hv ↦ ?_⟩⟩
  · simpa [ca, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] using And.intro (hxn v hv 0) (hxn v hv 1)
  · simpa [cb] using And.intro (hxn v hv 2) (hxn v hv 3)

/-- The conditions on a pivot. -/
def Good (V : Finset Place) (L : ℕ) (k₀ s₀ g : Z.G) (z : Vec Z) : Prop := np z ≠ 0 ∧
  MD V L (tri k₀ s₀ (mat g) z (im z)).1 ∧ MD V L (tri k₀ s₀ (mat g) z (im z)).2.1 ∧
  MD V L (tri k₀ s₀ (mat g) z (im z)).2.2

theorem eventually_good (hV : Pl.V.Nonempty) {k₀ s₀ : Z.G} (H : Gen k₀ s₀) (L : ℕ)
    {g : Y → Z.G} {z : Y → Vec Z}
    (tg : Tendsto (fun y ↦ mat (g y)) l (𝓝 (mat (k₀ * s₀ * k₀⁻¹))))
    (tz : Tendsto z l (𝓝 (av k₀ e0))) : ∀ᶠ y in l, Good Pl.V L k₀ s₀ (g y) (z y) := by
  have tn := tcomp (F := fun z : Vec Z ↦ (Fz Z).n2 (z 1) (z 2)) (c_n2 continuous_id') tz
  have tm : Tendsto (fun y ↦ im (z y)) l (𝓝 (im (av k₀ e0))) := tn.inv₀ (n2_ne H.hnp)
  have ct := c_tri k₀ s₀ (G := fun q : M3 Z.K × Vec Z × Z.K ↦ q.1) (z := fun q ↦ q.2.1)
    (m := fun q ↦ q.2.2) continuous_fst continuous_snd.fst continuous_snd.snd
  have tt := tcomp (f := fun y ↦ (mat (g y), z y, im (z y))) ct
    (tg.prodMk_nhds (tz.prodMk_nhds tm))
  simp only [tri_self H] at tt
  have t1 := tcomp (F := fun q : M3 Z.K × M3 Z.K × M3 Z.K ↦ q.1) continuous_fst tt
  have t2 := tcomp (F := fun q : M3 Z.K × M3 Z.K × M3 Z.K ↦ q.2.1) continuous_snd.fst tt
  have t3 := tcomp (F := fun q : M3 Z.K × M3 Z.K × M3 Z.K ↦ q.2.2) continuous_snd.snd tt
  filter_upwards [eventually_ne' hV tn (n2_ne H.hnp), eventually_MD t1 L, eventually_MD t2 L,
    eventually_MD t3 L] with y h1 h2 h3 h4
  exact ⟨np_ne h1, h2, h3, h4⟩

theorem deep_of_good {V : Finset Place} {L : ℕ} {k₀ s₀ g k s : Z.G} {z : Vec Z}
    (hk : DeepOn Z V L k₀) (hs : DeepOn Z V L s₀) (G : Good V L k₀ s₀ g z)
    (ek : mat k = km k₀ (im z) z) (es : mat s = sm (mat k) (im z) (av g e0))
    (er : mat ((k * s * k⁻¹)⁻¹ * g) = rm (mat k) (mat s) (mat g)) :
    DeepOn Z V L k ∧ DeepOn Z V L s ∧ DeepOn Z V L ((k * s * k⁻¹)⁻¹ * g) := by
  obtain ⟨-, h1, h2, h3⟩ := G
  have e : tri k₀ s₀ (mat g) z (im z) =
      (mat (k₀⁻¹ * k), mat (s₀⁻¹ * s), mat ((k * s * k⁻¹)⁻¹ * g)) := by
    rw [er, mat_mul k₀⁻¹, mat_mul s₀⁻¹, es, ek]; rfl
  rw [e] at h1 h2 h3
  exact ⟨deep_of_rel hk (deep_of_MD h1), deep_of_rel hs (deep_of_MD h2), deep_of_MD h3⟩

theorem core (hp : Z.p ∉ Pl.V) (hV : Pl.V.Nonempty) (m n₀ : ℕ) (M : Subgroup Z.G)
    (hN : ∀ u, DeepOn Z Pl.V m u → ∀ x ∈ M, u * x * u⁻¹ ∈ M)
    (hM : ∀ h, InH (mat h) → DeepOn Z Pl.V n₀ h → h ∈ M) :
    ∃ n : ℕ, ∀ g, DeepOn Z Pl.V n g → g ∈ M := by
  obtain ⟨k₀, s₀, H, hk, hs⟩ := exists_gen (Z := Z) (max m n₀)
  have mem : ∀ k s : Z.G, DeepOn Z Pl.V (max m n₀) k → DeepOn Z Pl.V (max m n₀) s →
      InH (mat s) → k * s * k⁻¹ ∈ M := fun k s hk hs hH ↦
    hN k (deep_mono (le_max_left _ _) hk) s (hM s hH (deep_mono (le_max_right _ _) hs))
  have key : ∀ᶠ g in nb Pl.V (k₀ * s₀ * k₀⁻¹), g ∈ M := by
    filter_upwards [exists_piv hp hV H (P := Good Pl.V (max m n₀) k₀ s₀)
      (eventually_good hV H _)] with g ⟨z, hz, ho, G⟩
    obtain ⟨k, s, ek, es, hH, er, hH'⟩ := step k₀ g H.hnp hz G.1 ho
    obtain ⟨d1, d2, d3⟩ := deep_of_good hk hs G ek es er
    have := M.mul_mem (mem k s d1 d2 hH) (hM _ hH' (deep_mono (le_max_right _ _) d3))
    rwa [mul_inv_cancel_left] at this
  obtain ⟨n, hn⟩ := eventually_nb.1 key
  exact ⟨n, fun g hg ↦ by
    have := M.mul_mem (M.inv_mem (mem k₀ s₀ hk hs H.hH))
      (hn (k₀ * s₀ * k₀⁻¹ * g) (by rwa [inv_mul_cancel_left]))
    rwa [inv_mul_cancel_left] at this⟩

end C

theorem kneser : KneserCore := by
  intro Z hO _
  classical
  obtain ⟨v, hv⟩ := hO.infinite_adm.nonempty
  refine ⟨{v}, 0, fun V hV m _ n₀ M hN hM ↦ ?_⟩
  let _ : Pl := ⟨V.erase Z.p⟩
  have iff : ∀ n g, DeepOn Z (V.erase Z.p) n g ↔ DeepOn Z V n g := fun n g ↦
    ⟨fun h w hw ↦ by
      by_cases e : w = Z.p
      · subst e; exact inK_p n g
      · exact h w (Finset.mem_erase.2 ⟨e, hw⟩),
    fun h w hw ↦ h w (Finset.mem_of_mem_erase hw)⟩
  obtain ⟨n, hn⟩ := core (Z := Z) (Finset.notMem_erase _ _)
    ⟨v, Finset.mem_erase.2 ⟨hv.1.1, hV (Finset.mem_singleton_self v)⟩⟩ m n₀ M
    (fun u hu ↦ hN u ((iff m u).1 hu)) fun h hH hd ↦ hM h hH ((iff n₀ h).1 hd)
  exact ⟨n, fun g hg ↦ hn g ((iff n g).2 hg)⟩

end

end TorusLib.Kn
