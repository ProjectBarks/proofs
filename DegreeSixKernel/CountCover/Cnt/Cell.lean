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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CountCover.Cnt.Box
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The count in one cell with uniform constants
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg Finset

noncomputable section
/-- The box of a cell. -/
def bx (C : ℝ) (κ : V6 ℝ) : Finset (V6 ℤ) := Slab.rbox (blo κ (27 * C ^ 2)) (blen κ (27 * C ^ 2))

/-- The crude count of a cell. -/
theorem vol_le {C H θ m : ℝ} {κ : V6 ℝ} (hs : Scales H θ κ) (hκ : ∀ k, κ k ≤ m) :
    ∏ k, (blen κ (27 * C ^ 2) k : ℝ) ≤ (54 * C ^ 2 + 3 * m) ^ 6 * H ^ 6 :=
  prod_le_of_kap hs.pos hs.prod hs.hH _ (fun _ => by positivity) fun k => by
    linarith [blen_le (B := 27 * C ^ 2) hs.pos (by positivity) k, hκ k]

theorem card_bx_le {C H θ m : ℝ} {κ : V6 ℝ} (hs : Scales H θ κ) (hκ : ∀ k, κ k ≤ m)
    {S : Finset (V6 ℤ)} (hS : S ⊆ bx C κ) :
    (S.card : ℝ) ≤ (54 * C ^ 2 + 3 * m) ^ 6 * H ^ 6 := by
  refine le_trans ?_ (vol_le hs hκ)
  have := card_le_card hS
  rw [bx, Slab.card_rbox] at this
  exact_mod_cast this

/-- Estimates between nearby points, with one constant. -/
theorem exists_near {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {H θ d : ℝ} {κ : V6 ℝ} {x y : V6 ℤ} {p q : Pt}, Scales H θ κ → p.Ok C κ x → q.Ok C κ y →
      0 ≤ d → A * d ≤ 1 → Bnd d (sym (nm κ y) - sym (nm κ x)) →
      |H * q.l - (H * p.l + Disc.linZ (gr H κ p) (y - x))| ≤ A * (H * d ^ 2) ∧
        Bnd (A * d) (rk q.ev - rk p.ev) := by
  have c4 : 1 ≤ C ^ 4 := one_le_pow₀ hC
  have c2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  refine ⟨9000 * C ^ 4, by linarith, fun {H θ d κ x y p q} hs h h' hd0 hd hV => ?_⟩
  have := mul_le_mul_of_nonneg_right c2 hd0
  obtain ⟨k1, k2⟩ := near hs h h' (by nlinarith) hV
  have := hs.hH
  constructor
  · refine k1.trans ?_
    rw [show H * (100 * (9 * (C ^ 2 * d)) ^ 2) = 8100 * C ^ 4 * (H * d ^ 2) by ring]
    gcongr; norm_num
  · refine bnd_mono k2 ?_
    rw [show 9 * (C ^ 2 * (50 * (9 * (C ^ 2 * d)))) = 4050 * C ^ 4 * d by ring]
    gcongr; norm_num

/-- The slab count for points with eigenvectors near that of `x0`, with one constant. -/
theorem exists_slab {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {H θ η m : ℝ} {κ : V6 ℝ} {x0 : V6 ℤ} (pt : V6 ℤ → Pt) (T : Finset (V6 ℤ)),
      Scales H θ κ → (∀ k, κ k ≤ m) → m ≤ 1 → 0 ≤ m → 0 ≤ η → A * η ≤ 1 →
      (pt x0).Ok C κ x0 → (∀ y ∈ T, (pt y).Ok C κ y) →
      (∀ y ∈ T, Bnd η (rk (pt y).ev - rk (pt x0).ev)) →
      (T.card : ℝ) ≤ A * H ^ 6 * (η + m) ^ 2 := by
  have c2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  set V := (54 * C ^ 2 + 3 * 1) ^ 6 with hV
  set W := 4 * (6 : ℝ) ^ 2 * (120 * C ^ 4) ^ 3 *
    (8 * (9 * (C ^ 2 * (27 * C ^ 2)) + 2) * (9 * C ^ 2)) + 1 with hW
  have W1 : 1 ≤ W := by rw [hW]; have : (0 : ℝ) ≤ 4 * (6 : ℝ) ^ 2 * (120 * C ^ 4) ^ 3 *
    (8 * (9 * (C ^ 2 * (27 * C ^ 2)) + 2) * (9 * C ^ 2)) := by positivity
                        linarith
  have V0 : 0 ≤ V := by positivity
  refine ⟨V * W ^ 2 + 18 * C ^ 2, by nlinarith, ?_⟩
  intro H θ η m κ x0 pt T hs hκ hm1 hm0 hη hA o0 hT hclose
  have hA' : 18 * C ^ 2 * η ≤ 1 := le_trans (by gcongr; nlinarith [sq_nonneg W]) hA
  set ξ := 8 * (9 * (C ^ 2 * (27 * C ^ 2)) + 2) * (9 * (C ^ 2 * η)) with hξ
  have hslab : ∀ y ∈ T, |Slab.lf (sf κ (pt x0).F 1) y| ≤ ξ ∧
      |Slab.lf (sf κ (pt x0).F 2) y| ≤ ξ := by
    intro y hy
    rw [lf_sf, lf_sf]
    exact slab o0.frm (hT y hy).frm (hT y hy).spec (bnd_pb o0.bnd (hT y hy).bnd_nm)
      (by linarith) (rk_into o0.bnd' (hclose y hy))
  have hκ2 : ∀ k, κ k ≤ 1 := fun k => (hκ k).trans hm1
  obtain ⟨i, j, -, hij⟩ := Slab.card_slab_le' (blo κ (27 * C ^ 2)) (blen κ (27 * C ^ 2))
    (one_le_blen _ _) (sf κ (pt x0).F 1) (sf κ (pt x0).F 2) (sv κ (pt x0).F 1)
    (sv κ (pt x0).F 2) (C := 120 * C ^ 4) (η := ξ) (by positivity) (by positivity)
    (sf_le o0 hC hs hκ2 1) (sf_le o0 hC hs hκ2 2) (sv_le o0 hC hs 1) (sv_le o0 hC hs 2)
    (by rw [sf_sv hs.pos]; simp [eu]) (by rw [sf_sv hs.pos]; simp [eu])
    (by rw [sf_sv hs.pos]; simp [eu]) (by rw [sf_sv hs.pos]; simp [eu])
    T (fun y hy => (hT y hy).mem hs.pos) hslab
  have hv : ∏ k, (blen κ (27 * C ^ 2) k : ℝ) ≤ V * H ^ 6 :=
    (vol_le hs hκ2).trans_eq (by rw [hV])
  have hside : ∀ k, 4 * (Fintype.card (Fin 6) : ℝ) ^ 2 * (120 * C ^ 4) ^ 3 * ξ +
      1 / blen κ (27 * C ^ 2) k ≤ W * (η + m) := by
    intro k
    have a1 : 1 / (blen κ (27 * C ^ 2) k : ℝ) ≤ m := by
      have := one_le_blen κ (27 * C ^ 2) k
      have l0 : (0 : ℝ) < blen κ (27 * C ^ 2) k := by exact_mod_cast this
      rw [div_le_iff₀ l0]
      have := (le_blen (B := 27 * C ^ 2) hs.pos k).trans
        (mul_le_mul_of_nonneg_right (hκ k) l0.le)
      linarith
    rw [Fintype.card_fin, hW, hξ]; push_cast
    have := mul_le_mul_of_nonneg_right W1 hm0
    rw [hW] at this
    linarith
  have := hs.hH
  calc (T.card : ℝ) ≤ _ := hij
    _ ≤ V * H ^ 6 * ((W * (η + m)) * (W * (η + m))) := by
        gcongr
        · exact hside i
        · exact hside j
    _ = V * W ^ 2 * H ^ 6 * (η + m) ^ 2 := by ring
    _ ≤ _ := by gcongr; nlinarith

/-- The shift `T ↦ T + 1` in coordinates. -/
def s0 : V6 ℤ := co J

/-- The point `x` is a shift by some integer of a point in `B` modulo `P`, and its real
eigenvalue `t` is near a half integer. -/
def Cond {P : ℕ} (B : Finset (V6 (ZMod P))) (t : ℝ) (x : V6 ℤ) : Prop :=
  ∃ k : ℤ, |t - k - -(1 / 2)| ≤ 3 / 100 ∧ Disc.redZ P (x - k • s0) ∈ B

/-- The good part of the count. -/
theorem good_le {C H θ : ℝ} {κ : V6 ℝ} {P N : ℕ} [NeZero P] (hN : 0 < N) {ρ : ℝ}
    (hs : Scales H θ κ) (hρ : (P : ℝ) ≤ N * ρ) (hκ : ∀ k, κ k * (P * N) ≤ 1) (b : ℝ)
    (hb : 0 ≤ b) :
    (∏ i, ((blen κ (27 * C ^ 2) i : ℝ) / (P * N) + 2)) *
      (4 * b * P * (N : ℝ) ^ Fintype.card (Fin 6) * (1 / ((5 * P : ℕ) : ℝ) + 1 / (N * ρ))) ≤
      8 * (54 * C ^ 2 + 5) ^ 6 * H ^ 6 * (b / (P : ℝ) ^ 6) := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∏ i, ((blen κ (27 * C ^ 2) i : ℝ) + 2 * (P * N)) ≤ (54 * C ^ 2 + 5) ^ 6 * H ^ 6 := by
    refine prod_le_of_kap hs.pos hs.prod hs.hH _ (fun _ => by positivity) fun k => ?_
    have := blen_le (B := 27 * C ^ 2) hs.pos (by positivity) k
    have hPN : (1 : ℝ) ≤ P * N := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)) (by exact_mod_cast hN)
    have := (le_mul_of_one_le_right (hs.pos k).le hPN).trans (hκ k)
    linarith [hκ k]
  have e : ∏ i, ((blen κ (27 * C ^ 2) i : ℝ) / (P * N) + 2) =
      (∏ i, ((blen κ (27 * C ^ 2) i : ℝ) + 2 * (P * N))) / ((P : ℝ) ^ 6 * (N : ℝ) ^ 6) := by
    rw [← mul_pow, show ((P : ℝ) * N) ^ 6 = ∏ _i : Fin 6, (P : ℝ) * N by simp,
      ← prod_div_distrib]
    exact prod_congr rfl fun i _ => by field_simp
  have h2 : (P : ℝ) * (1 / ((5 * P : ℕ) : ℝ) + 1 / (N * ρ)) ≤ 2 := by
    push_cast
    rw [mul_add, show (P : ℝ) * (1 / (5 * P)) = 1 / 5 by field_simp, mul_one_div]
    have : (P : ℝ) / (N * ρ) ≤ 1 := (div_le_one (hP.trans_le hρ)).2 hρ
    linarith
  have hρ0 : 0 < (N : ℝ) * ρ := hP.trans_le hρ
  rw [e, Fintype.card_fin]
  calc _ = 4 * (∏ i, ((blen κ (27 * C ^ 2) i : ℝ) + 2 * (P * N))) * (b / (P : ℝ) ^ 6) *
        ((P : ℝ) * (1 / ((5 * P : ℕ) : ℝ) + 1 / (N * ρ))) := by field_simp
    _ ≤ 4 * ((54 * C ^ 2 + 5) ^ 6 * H ^ 6) * (b / (P : ℝ) ^ 6) * 2 := by gcongr
    _ = _ := by ring

/-- **The count in one cell.** -/
theorem exists_cell {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {H θ ρ : ℝ} {κ : V6 ℝ} {P N : ℕ} [NeZero P], Scales H θ κ → 0 < N → 0 < ρ → ρ ≤ 1 →
      (P : ℝ) ≤ N * ρ → A * (θ * (P * N)) ^ 2 ≤ H → A * (ρ * θ + θ * (P * N) / H) ≤ 1 →
      ∀ (B : Finset (V6 (ZMod P))) (S : Finset (V6 ℤ)) (pt : V6 ℤ → Pt),
      (∀ x ∈ S, (pt x).Ok C κ x) → (∀ x ∈ S, Cond B (H * (pt x).l) x) →
      (S.card : ℝ) ≤ A * H ^ 6 * (B.card / (P : ℝ) ^ 6 +
        (P * θ) ^ 7 * (ρ * θ + θ * (P * N) / H) ^ 2) := by
  obtain ⟨A1, hA1, near'⟩ := exists_near hC
  obtain ⟨A2, hA2, slab'⟩ := exists_slab hC
  set G := 8 * (54 * C ^ 2 + 5) ^ 6 with hG
  set Q := 5 * (2 * (5 * (2 * C ^ 2) + 2) + 1) ^ 6 with hQ
  set E := A2 * (A1 + 3) ^ 2 with hE
  have G0 : 0 ≤ G := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have E0 : 0 ≤ E := by positivity
  have QE : 0 ≤ Q * E := by positivity
  refine ⟨G + Q * E + 100 * A1 + A2 * (A1 + 2) + 1, by nlinarith, ?_⟩
  intro H θ ρ κ P N _ hs hN hρ hρ1 hNρ hL hsmall B S pt hS hcond
  set A := G + Q * E + 100 * A1 + A2 * (A1 + 2) + 1 with hA
  have hH := hs.hH
  have θ1 := hs.hθ
  have θ0 : 0 < θ := by linarith
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have L1 : (1 : ℝ) ≤ P * N := one_le_mul_of_one_le_of_one_le hP1 hN1
  set d := θ * (P * N) / H with hd
  have d0 : 0 < d := by positivity
  have hdL : θ * (P * N) ≤ d * H := by rw [hd, div_mul_cancel₀ _ hH.ne']
  have r0 : 0 < ρ * θ := by positivity
  have A12 : 0 ≤ A2 * (A1 + 2) := by positivity
  have mono : ∀ {c t : ℝ}, c ≤ A → 0 ≤ t → c * t ≤ A * t := fun hc ht =>
    mul_le_mul_of_nonneg_right hc ht
  have k1 : A1 * d ≤ 1 := (mono (by rw [hA]; linarith) d0.le).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsmall)
  have k2 : A1 * (H * d ^ 2) ≤ 1 / 100 := by
    have : 100 * A1 * (θ * (P * N)) ^ 2 ≤ H := (mono (by rw [hA]; linarith) (by positivity)).trans hL
    rw [hd, show A1 * (H * (θ * (P * N) / H) ^ 2) = 100 * A1 * (θ * (P * N)) ^ 2 / H / 100 by
      field_simp]
    gcongr; exact (div_le_one hH).2 this
  set η := A1 * d + 2 * ρ * θ with hη
  have η0 : 0 ≤ η := by positivity
  have ηle : η ≤ (A1 + 2) * (ρ * θ + d) := by rw [hη]; nlinarith
  have k3 : A2 * η ≤ 1 := by
    calc A2 * η ≤ A2 * ((A1 + 2) * (ρ * θ + d)) := by gcongr
      _ = A2 * (A1 + 2) * (ρ * θ + d) := by ring
      _ ≤ _ := (mono (by rw [hA]; linarith) (by positivity)).trans hsmall
  have d1 : d ≤ 1 := (le_mul_of_one_le_left d0.le hA1).trans k1
  have k4 : ∀ k, κ k * (P * N) ≤ d := fun k => by
    rw [hd, le_div_iff₀ hH]
    calc κ k * (P * N) * H = H * κ k * (P * N) := by ring
      _ ≤ _ := by gcongr; exact hs.le k
  have k5 : ∀ k, κ k ≤ d := fun k => (le_mul_of_one_le_right (hs.pos k).le L1).trans (k4 k)
  have main := Cubes.card_le_of_cubes (P := P) (K := 5 * P) hN
    (by have := Nat.pos_of_ne_zero (NeZero.ne P); omega) (G := 2 * C ^ 2 * θ) (ε := 1 / 100)
    (E := A2 * H ^ 6 * (η + d) ^ 2) hρ hρ1 (by positivity) (by positivity)
    (blo κ (27 * C ^ 2)) s0 (blen κ (27 * C ^ 2)) (-(1 / 2)) (3 / 100)
    (by push_cast; linarith) B S (fun x hx => (hS x hx).mem hs.pos)
    (fun x => H * (pt x).l) (fun x => gr H κ (pt x)) (fun x hx => gr_le hs (hS x hx))
    (fun x hx y hy hxy =>
      ((near' hs (hS x hx) (hS y hy) d0.le k1 (bnd_diff hs hdL hxy)).1).trans k2) hcond
    (fun ν z hν _ T hT h => by
      rcases T.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
      · simp; positivity
      obtain ⟨x0, hx0, -, hz0⟩ := h y0 hy0
      refine slab' pt T hs k5 d1 d0.le η0 k3 (hS x0 hx0) (fun y hy => hS y (hT hy))
        fun y hy => ?_
      obtain ⟨x, hx, hxy, hz⟩ := h y hy
      exact bnd_trans (near' hs (hS x hx) (hS y (hT hy)) d0.le k1 (bnd_diff hs hdL hxy)).2
        (close_of_gr hs (by exact_mod_cast hν) hz hz0))
  refine main.trans ?_
  have g := good_le (C := C) hN hs hNρ (fun k => (k4 k).trans d1) B.card (by positivity)
  have Pθ : (1 : ℝ) ≤ P * θ := one_le_mul_of_one_le_of_one_le hP1 θ1
  have cnd : ((5 * P : ℕ) : ℝ) * (2 * (((5 * P : ℕ) : ℝ) * (2 * C ^ 2 * θ) + 2) + 1) ^
      Fintype.card (Fin 6) ≤ Q * (P * θ) ^ 7 := by
    rw [Fintype.card_fin, hQ]; push_cast
    calc 5 * (P : ℝ) * (2 * (5 * P * (2 * C ^ 2 * θ) + 2) + 1) ^ 6 ≤
        5 * (P * θ) * ((2 * (5 * (2 * C ^ 2) + 2) + 1) * (P * θ)) ^ 6 := by
          gcongr
          · exact le_mul_of_one_le_right (by positivity) θ1
          · linarith
      _ = _ := by ring
  have exc : A2 * H ^ 6 * (η + d) ^ 2 ≤ E * H ^ 6 * (ρ * θ + d) ^ 2 := by
    calc _ ≤ A2 * H ^ 6 * ((A1 + 3) * (ρ * θ + d)) ^ 2 := by gcongr; linarith
      _ = _ := by rw [hE]; ring
  refine (add_le_add g (mul_le_mul cnd exc (by positivity) (by positivity))).trans ?_
  calc _ = G * (H ^ 6 * (B.card / (P : ℝ) ^ 6)) +
        Q * E * (H ^ 6 * ((P * θ) ^ 7 * (ρ * θ + d) ^ 2)) := by ring
    _ ≤ A * (H ^ 6 * (B.card / (P : ℝ) ^ 6)) +
        A * (H ^ 6 * ((P * θ) ^ 7 * (ρ * θ + d) ^ 2)) :=
        add_le_add (mono (by rw [hA]; linarith) (by positivity))
          (mono (by rw [hA]; linarith) (by positivity))
    _ = _ := by ring

end

end CountCover.Cnt
end
