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

public import CubicKernel.Base
public import CubicKernel.BadBound.Count

@[expose] public section

/-!
# The upper bound for bad members

Each bad member gives a pair of unimodular forms. Both eigenframes are reduced into dyadic
cells. Shallow cells are counted by the kernel bound, deep cells on either side by the cusp
bound.
-/

set_option linter.all false

namespace CubicKernel.Forms.B

open Matrix CubicKernel.Layers Finset Filter
open CubicKernel.Core (cub fB fC InRegion Req Fam Member Detected)
open CubicKernel.Core.BB hiding pb qf
open CubicKernel.Forms.Cusp (InCusp card_cusp_le)

noncomputable section

/-- The pencil of a member. -/
def fm (N : ℕ) (pq : ℤ × ℤ) (x : ℤ) : ℤ := cub (fB N pq.1) (fC N pq.1 pq.2) (-1) x

theorem fm_inj {N : ℕ} (hN : N ≠ 0) {p p' : ℤ × ℤ} (h : ∀ x, fm N p x = fm N p' x) : p = p' := by
  have h1 := h 1; have h2 := h (-1)
  simp only [fm, cub, fB, fC] at h1 h2
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have e1 : (N : ℤ) ^ 2 * p.1 = (N : ℤ) ^ 2 * p'.1 := by linarith
  have e2 : (N : ℤ) ^ 3 * p.2 = (N : ℤ) ^ 3 * p'.2 := by linarith
  exact Prod.ext (mul_left_cancel₀ (pow_ne_zero _ hN') e1)
    (mul_left_cancel₀ (pow_ne_zero _ hN') e2)

theorem castM_pb {R : Type} [CommRing R] (g A : Mat3 ℤ) :
    castM R (pb g A) = pb (castM R g) (castM R A) := by
  simp only [castM, pb, Matrix.map_mul, transpose_map]

/-- The admissible elements. -/
def Adm {R : Req} {F : Fam R} {C θ : ℝ} (E : Encoding F C θ) (a b : Bool) (γ : GZ) : Prop :=
  red E.q γ ∈ adm E.cond (std a) (std b)

theorem cond_pb {R : Req} {F : Fam R} {C θ : ℝ} (E : Encoding F C θ) {A B : Mat3 ℤ}
    (h : E.cond (castM _ A) (castM _ B)) (g : GZ) :
    E.cond (castM _ (pb (mat g) A)) (castM _ (pb (mat g) B)) := by
  rw [castM_pb, castM_pb]; exact E.inv (red E.q g) _ _ h

theorem exists_pt_of_good (hcl : Classify) {X C C' θ : ℝ} (hX : 100 ≤ X) (hC : 0 ≤ C)
    (hR : ∀ (b : Bool) (W : SL), Maj (std b) W → Nonempty (Rdc C b W))
    {R : Req} {F : Fam R} (E : Encoding F C' θ) {pq : ℤ × ℤ}
    (hreg : InRegion X (fB F.N pq.1) (fC F.N pq.1 pq.2)) {A B : Mat3 ℤ}
    (hg : GoodPair F.N pq.1 pq.2 A B) (hcond : E.cond (castM _ A) (castM _ B)) :
    Nonempty (Pt (3 * (4 * C) + 3 * (1 * C)) (48 * C ^ 2 * X + X) X (Adm E) (fm F.N pq)) := by
  have hpr : Pr (fm F.N pq) A B := ⟨hg.ua, hg.ub, hg.pencil, hg.nozero, hg.nodual⟩
  obtain ⟨a, g, rfl⟩ := hcl A hg.ua
  obtain ⟨b, h, rfl⟩ := hcl B hg.ub
  have hpr' := hpr.pb g⁻¹
  have eB : pb (mat g⁻¹) (CubicKernel.Core.BB.pb (mat h) (std b)) = pb (mat (h * g⁻¹)) (std b) :=
    (pb_mul h g⁻¹ _).symm
  rw [show pb (mat g⁻¹) (CubicKernel.Core.BB.pb (mat g) (std a)) = std a from pb_inv_cancel g _, eB]
    at hpr'
  obtain ⟨r, s, σ, hr, hroots⟩ := exists_roots hX hreg
  refine exists_pt (by linarith) hC hR hpr' (fun d γ' hd e => ?_) hr
    fun x => (pen_real hpr'.pen x).trans (hroots x)
  have := cond_pb E hcond (g⁻¹ * d)
  have e1 : pb (mat (g⁻¹ * d)) (CubicKernel.Core.BB.pb (mat g) (std a)) = std a := by
    rw [pb_mul]; exact (congrArg (pb (mat d)) (pb_inv_cancel g _)).trans hd
  have e2 : pb (mat (g⁻¹ * d)) (CubicKernel.Core.BB.pb (mat h) (std b)) = pb (mat γ') (std b) := by
    rw [pb_mul, eB, e]
  rw [e1, e2, castM_pb] at this
  exact this

/-! ### Parameters -/

theorem exists_K {u : ℝ} (hu : 2 ≤ u) : ∃ K : ℕ, K ≠ 0 ∧ u ^ 2 ≤ 2 ^ K ∧ (2 : ℝ) ^ K ≤ u ^ 4 := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := u ^ 2) (y := 2) (by nlinarith) one_lt_two
  refine ⟨n + 1, by omega, h2.le, ?_⟩
  rw [pow_succ]
  have : 2 ≤ u ^ 2 := by nlinarith
  nlinarith

theorem ev_params {δ c Cc w : ℝ} (hδ : 0 < δ) (hc : 1 ≤ c) (hCc : 0 ≤ Cc) (hw : 0 < w) :
    ∀ᶠ X : ℝ in atTop, 100 ≤ X ∧ ∃ K : ℕ, K ≠ 0 ∧ (2 : ℝ) ^ K ≤ X ^ δ ∧
      4 * (Cc * (c * X) ^ 3 * (c * X) ^ (δ / 4)) / 2 ^ K ≤ w * X ^ 3 := by
  have hη : 0 < δ / 4 := by positivity
  set L := 4 * Cc * c ^ 3 * c ^ (δ / 4)
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 2 (L / w))] with X hX hu
  refine ⟨hX, ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨K, hK, k1, k2⟩ := exists_K ((le_max_left _ _).trans hu)
  have hL : L ≤ X ^ (δ / 4) * w := (div_le_iff₀ hw).1 ((le_max_right _ _).trans hu)
  refine ⟨K, hK, k2.trans_eq ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  · rw [Real.mul_rpow (by linarith) hX0.le, div_le_iff₀ (by positivity)]
    set u := X ^ (δ / 4)
    have hu0 : 0 ≤ u := by positivity
    calc _ = L * (u * X ^ 3) := by simp only [L]; ring
      _ ≤ u * w * (u * X ^ 3) := by gcongr
      _ = w * X ^ 3 * u ^ 2 := by ring
      _ ≤ _ := by gcongr

/-! ### Assembly -/

theorem card_pts_le {α : Type} {R Y X M M' : ℝ} {Φ : Bool → Bool → GZ → Prop} {K : ℕ}
    (hK : K ≠ 0) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hc : ∀ a b, ∀ k < K, ∀ l < K, ∀ T : Finset GZ,
      (∀ γ ∈ T, Φ a b γ ∧ InCell R X (mat (dk l)) (mat (dk k)⁻¹) (zm (mat γ))) →
      (T.card : ℝ) ≤ M)
    (hc' : ∀ k, ∀ T : Finset (Mat3 ℤ), (∀ m ∈ T, InCusp 1 Y (2 ^ k) m) → (T.card : ℝ) ≤ M')
    (S : Finset α) (f : α → ℤ → ℤ) (hf : ∀ s ∈ S, ∀ s' ∈ S, (∀ x, f s x = f s' x) → s = s')
    (P : ∀ s, Pt R Y X Φ (f s)) : (S.card : ℝ) ≤ 16 * M + 4 * M' / 2 ^ K := by
  classical
  have h1 := card_side_le hM' hK hc' (S.filter fun s => K ≤ (P s).A.k) f
    (fun s hs s' hs' => hf s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1) (fun s => (P s).A)
    fun s hs => (mem_filter.1 hs).2
  have h2 := card_side_le hM' hK hc' (S.filter fun s => K ≤ (P s).B.k) f
    (fun s hs s' hs' => hf s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1) (fun s => (P s).B)
    fun s hs => (mem_filter.1 hs).2
  have h3 := card_body_le hM hc (S.filter fun s => (P s).A.k < K ∧ (P s).B.k < K) f
    (fun s hs s' hs' => hf s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1) P
    fun s hs => (mem_filter.1 hs).2
  have h4 : S.card ≤ (S.filter fun s => K ≤ (P s).A.k).card +
      (S.filter fun s => K ≤ (P s).B.k).card +
      (S.filter fun s => (P s).A.k < K ∧ (P s).B.k < K).card := by
    refine (card_le_card fun s hs => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_union, mem_filter, hs, true_and]; omega
  have h5 := (Nat.cast_le (α := ℝ)).2 h4
  push_cast at h5
  have : 4 * M' / 2 ^ K = 2 * M' / 2 ^ K + 2 * M' / 2 ^ K := by ring
  linarith

theorem vol_pos {R : Req} (F : Fam R) : 0 < F.vol := by
  have : 0 < F.N := Nat.pos_of_ne_zero F.fits.1
  have : 0 < ∏ p ∈ F.N.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  unfold Fam.vol; positivity

/-- A common exponent for the four pairs of standard forms. -/
theorem common_delta {Q : Bool → Bool → ℝ → ℝ → Prop}
    (h : ∀ a b, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in atTop, ∀ ρ, ρ ≤ X ^ δ → Q a b X ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in atTop, ∀ a b ρ, ρ ≤ X ^ δ → Q a b X ρ := by
  choose d hd hQ using h
  set δ := min (min (d true true) (d true false)) (min (d false true) (d false false))
  have hle : ∀ a b, δ ≤ d a b := by
    intro a b; cases a <;> cases b <;> simp [δ]
  refine ⟨δ, by simp [δ, hd], ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hQ true true, hQ true false, hQ false true,
    hQ false false] with X hX h1 h2 h3 h4 a b ρ hρ
  have := hρ.trans (Real.rpow_le_rpow_of_exponent_le hX (hle a b))
  cases a <;> cases b
  exacts [h4 _ this, h3 _ this, h2 _ this, h1 _ this]

end

end CubicKernel.Forms.B

namespace CubicKernel.Forms

open Matrix CubicKernel.Layers Finset Filter CubicKernel.Forms.B
open CubicKernel.Core (cub fB fC InRegion Req Fam Member Detected)
open CubicKernel.Core.BB hiding pb qf

theorem badOf : BadOf := by
  rintro hcl ⟨C, θ, hθ0, hθ1, henc⟩ hker
  obtain ⟨C₁, hC₁, hR⟩ := exists_rdc
  obtain ⟨Ck, hCk, hk⟩ := hker (3 * (4 * C₁) + 3 * (1 * C₁))
  set c : ℝ := 48 * C₁ ^ 2 + 1 with hcdef
  have hc : 1 ≤ c := by rw [hcdef]; nlinarith [sq_nonneg C₁]
  refine ⟨16 * (Ck * max C 0 + 1) + 1, θ, hθ0, hθ1, fun R F => ?_⟩
  obtain ⟨E⟩ := henc R F
  set w := θ ^ R.Qv.card * F.vol with hwdef
  have hw : 0 < w := mul_pos (pow_pos hθ0 _) (vol_pos F)
  set M₀ := (Ck * max C 0 + 1) * w with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  obtain ⟨δ, hδ, hbody⟩ := common_delta (Q := fun a b X ρ => ∀ k l : ℕ, (2 : ℝ) ^ k ≤ ρ →
    (2 : ℝ) ^ l ≤ ρ → ∀ T : Finset GZ,
      (∀ γ ∈ T, Adm E a b γ ∧ InCell (3 * (4 * C₁) + 3 * (1 * C₁)) X (mat (dk l))
        (mat (dk k)⁻¹) (zm (mat γ))) → (T.card : ℝ) ≤ M₀ * X ^ 3) fun a b => by
    obtain ⟨δ, hδ, h⟩ := hk E.q E.q_pos (adm E.cond (std a) (std b))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h w hw, eventually_ge_atTop (0 : ℝ)] with X hX hX0 ρ hρ k l hk' hl' T hT
    refine (hX _ _ (det_mat _) (det_mat _) (bnd_mono (bnd_dk l).1 (hl'.trans hρ))
      (bnd_mono (bnd_dk k).2 (hk'.trans hρ)) T hT).trans ?_
    have hd : CubicKernel.Core.BB.dens (adm E.cond (std a) (std b)) ≤ max C 0 * w := by
      refine (E.density _ _ (unimod_std a) (unimod_std b)).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le
    have : Ck * CubicKernel.Core.BB.dens (adm E.cond (std a) (std b)) + w ≤ M₀ := by
      rw [hM₀]; nlinarith [mul_le_mul_of_nonneg_left hd hCk]
    gcongr
  obtain ⟨Cc, hCc, hcusp⟩ := Cusp.card_cusp_le (η := δ / 4) (by positivity)
  filter_upwards [hbody, ev_params hδ hc hCc hw] with X hb ⟨hX, K, hK, hKX, hcu⟩ S hS
  have hX0 : 0 < X := by linarith
  have hY : 48 * C₁ ^ 2 * X + X = c * X := by rw [hcdef]; ring
  have hpt : ∀ p : S, Nonempty (Pt (3 * (4 * C₁) + 3 * (1 * C₁)) (48 * C₁ ^ 2 * X + X) X
      (Adm E) (fm F.N p.1)) := fun p => by
    obtain ⟨m1, m2, m3⟩ := hS p.1 p.2
    obtain ⟨A, B, g1, g2⟩ := E.cover X _ _ m1 m2 m3
    exact exists_pt_of_good hcl hX hC₁ hR E m2.region g1 g2
  have hlt : ∀ k < K, (2 : ℝ) ^ k ≤ X ^ δ := fun k hk =>
    (pow_le_pow_right₀ one_le_two hk.le).trans hKX
  have := card_pts_le hK (M := M₀ * X ^ 3) (M' := Cc * (c * X) ^ 3 * (c * X) ^ (δ / 4))
    (by positivity) (by positivity)
    (fun a b k hk l hl => hb a b _ le_rfl k l (hlt k hk) (hlt l hl))
    (fun k T hT => hcusp 1 (c * X) (2 ^ k) (by nlinarith) (one_le_pow₀ one_le_two) T
      (fun m hm => hY ▸ hT m hm))
    S.attach (fun p => fm F.N p.1) (fun p _ p' _ e => Subtype.ext (fm_inj F.fits.1 e))
    fun p => (hpt p).some
  rw [card_attach] at this
  calc (S.card : ℝ) ≤ _ := this
    _ ≤ 16 * (M₀ * X ^ 3) + w * X ^ 3 := by linarith
    _ = _ := by rw [hM₀, hwdef]; ring

end CubicKernel.Forms
