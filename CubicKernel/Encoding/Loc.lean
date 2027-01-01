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
public import CubicKernel.KernelCount.Interface
public import CubicKernel.Forms.Pairs

@[expose] public section

/-! # The local mass formula -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

section Ring
variable {R : Type} [CommRing R]

theorem pb_pb (X Y B : M3 R) : pb X (pb Y B) = pb (Y * X) B := by
  simp only [pb, transpose_mul, Matrix.mul_assoc]

theorem pb_one (B : M3 R) : pb 1 B = B := by simp [pb]

theorem adj_mul {X : M3 R} (h : X.det = 1) : X.adjugate * X = 1 := by
  rw [adjugate_mul, h, one_smul]

theorem mul_adj {X : M3 R} (h : X.det = 1) : X * X.adjugate = 1 := by
  rw [mul_adjugate, h, one_smul]

theorem det_adj {X : M3 R} (h : X.det = 1) : X.adjugate.det = 1 := by
  rw [det_adjugate, h, one_pow]

theorem pb_adj {X G A : M3 R} (h : X.det = 1) (e : pb X G = A) : pb X.adjugate A = G := by
  rw [← e, pb_pb, mul_adj h, pb_one]

end Ring

section Field
variable {K : Type} [Field K] [Fintype K]

/-- Matrices of determinant one carrying `G` to `A`. -/
def fr (G A : M3 K) : Finset (M3 K) := univ.filter fun X => X.det = 1 ∧ pb X G = A

theorem mem_fr {G A X : M3 K} : X ∈ fr G A ↔ X.det = 1 ∧ pb X G = A := by simp [fr]

theorem card_fr_le (G A : M3 K) : (fr G A).card ≤ (fr A A).card := by
  rcases (fr G A).eq_empty_or_nonempty with h | ⟨Y, hY⟩
  · simp [h]
  obtain ⟨hY1, hY2⟩ := mem_fr.1 hY
  refine card_le_card_of_injOn (fun X => Y.adjugate * X) (fun X hX => ?_) fun X _ X' _ e => ?_
  · obtain ⟨h1, h2⟩ := mem_fr.1 hX
    exact mem_fr.2 ⟨by rw [det_mul, det_adj hY1, h1, one_mul], by rw [← pb_pb, pb_adj hY1 hY2, h2]⟩
  · simpa [← Matrix.mul_assoc, mul_adj hY1] using congrArg (Y * ·) e

variable (g : Cub K)

/-- Norm-one elements. -/
def U1 : Finset (Vec3 K) := univ.filter fun w => g.nrm w = 1

/-- Squares of norm-one elements. -/
def U2 : Finset (Vec3 K) := (U1 g).image fun w => g.mul w w

theorem mem_U1 {w : Vec3 K} : w ∈ U1 g ↔ g.nrm w = 1 := by simp [U1]

/-- `(A, M)` is the pair attached to `s` in the coordinates `X`. -/
def Wit (A M : M3 K) (s : Vec3 K) (X : M3 K) : Prop :=
  g.nrm s = 1 ∧ X.det = 1 ∧ pb X (g.gram s) = A ∧ pb X (g.gram (g.mul Cub.gen s)) = M

/-- The local condition. -/
def Loc (V : Finset (Vec3 K)) (A M : M3 K) : Prop := ∃ s ∈ V, ∃ X, Wit g A M s X

variable {g}

theorem Loc.pb {V : Finset (Vec3 K)} {A M Y : M3 K} (h : Loc g V A M) (hY : Y.det = 1) :
    Loc g V (pb Y A) (pb Y M) := by
  obtain ⟨s, hs, X, h1, h2, rfl, rfl⟩ := h
  exact ⟨s, hs, X * Y, h1, by rw [det_mul, h2, hY, one_mul], (pb_pb _ _ _).symm, (pb_pb _ _ _).symm⟩

/-- The action of `w` on `s`. -/
def tw (g : Cub K) (w s : Vec3 K) : Vec3 K := g.mul (g.mul (g.adj w) (g.adj w)) s

theorem pb_tw {w : Vec3 K} (hw : g.nrm w = 1) (s : Vec3 K) :
    pb (g.mulM w) (g.gram (tw g w s)) = g.gram s := by
  rw [pb, Cub.gram_congr, tw, ← g.mul_assoc, g.mul_assoc w, g.mul_left_comm w (g.adj w),
    ← g.mul_assoc, g.adj_mul_self hw, Cub.one_mul, Cub.one_mul]

theorem Wit.tw {A M X : M3 K} {s w : Vec3 K} (h : Wit g A M s X) (hw : g.nrm w = 1) :
    Wit g A M (tw g w s) (g.mulM w * X) := by
  obtain ⟨h1, h2, rfl, rfl⟩ := h
  refine ⟨by simp [En.tw, Cub.nrm_mul, Cub.nrm_adj, hw, h1], by rw [det_mul, Cub.det_mulM, hw, h2, one_mul],
    by rw [← pb_pb, pb_tw hw], ?_⟩
  rw [← pb_pb, En.tw, g.mul_left_comm]
  exact congrArg (pb X) (pb_tw hw _)

/-- The mass formula: each good `M` accounts for `|U1|` frames. -/
theorem card_loc_le (V : Finset (Vec3 K)) (hV : ∀ w ∈ U1 g, ∀ s ∈ V, tw g w s ∈ V) (A : M3 K) :
    (univ.filter (Loc g V A)).card * (U1 g).card ≤ V.card * (fr A A).card := by
  choose! s hs X hX using fun M (h : Loc g V A M) => h
  rw [← card_product]
  refine (card_le_mul_card_image_of_maps_to (f := fun x : M3 K × Vec3 K => tw g x.2 (s x.1))
    (t := V) (fun x hx => ?_) _ fun t _ => ?_).trans_eq (mul_comm _ _)
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact hV _ h2 _ (hs _ (mem_filter.1 h1).2)
  · have key : ∀ x ∈ (univ.filter (Loc g V A) ×ˢ U1 g).filter
        (fun x : M3 K × Vec3 K => tw g x.2 (s x.1) = t), Wit g A x.1 t (g.mulM x.2 * X x.1) := by
      intro x hx
      obtain ⟨hx, et⟩ := mem_filter.1 hx
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      exact et ▸ (hX _ (mem_filter.1 h1).2).tw ((mem_U1 g).1 h2)
    refine le_trans (card_le_card_of_injOn (fun x : M3 K × Vec3 K => g.mulM x.2 * X x.1)
      (fun x hx => mem_fr.2 ⟨(key x hx).2.1, (key x hx).2.2.1⟩) fun x hx y hy e => ?_)
      (card_fr_le (g.gram t) A)
    have a := key x hx
    have b := key y hy
    simp only at e
    rw [← e] at b
    have ex : x.1 = y.1 := a.2.2.2.symm.trans b.2.2.2
    rw [← ex] at e
    have h1 := (mem_product.1 (mem_filter.1 (mem_coe.1 hx)).1).1
    refine Prod.ext ex (g.mulM_injective ?_)
    simpa [Matrix.mul_assoc, mul_adj (hX _ (mem_filter.1 h1).2).2.1] using
      congrArg (· * (X x.1).adjugate) e

theorem U1_pos : 0 < (U1 g).card := card_pos.2 ⟨Cub.one, (mem_U1 g).2 g.nrm_one⟩

theorem card_loc1_le (A : M3 K) : (univ.filter (Loc g (U1 g) A)).card ≤ (fr A A).card := by
  have := card_loc_le (g := g) (U1 g) (fun w hw s hs => by
    rw [mem_U1] at *; simp [tw, Cub.nrm_mul, Cub.nrm_adj, hw, hs]) A
  rw [mul_comm] at this
  exact Nat.le_of_mul_le_mul_left this U1_pos

theorem card_loc2_le {e : Vec3 K} (he : g.nrm e = 1) (he2 : g.mul e e = Cub.one)
    (he1 : e ≠ Cub.one) (A : M3 K) : 2 * (univ.filter (Loc g (U2 g) A)).card ≤ (fr A A).card := by
  have h1 := card_loc_le (g := g) (U2 g) (fun w hw s hs => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
    rw [mem_U1] at hw hv
    refine mem_image.2 ⟨g.mul (g.adj w) v, (mem_U1 g).2 (by simp [Cub.nrm_mul, Cub.nrm_adj, hw, hv]), ?_⟩
    rw [tw, g.mul_assoc, g.mul_left_comm v, ← g.mul_assoc]) A
  have h2 : 2 * (U2 g).card ≤ (U1 g).card := by
    refine mul_card_image_le_card_of_maps_to (f := fun w => g.mul w w) (fun w hw => mem_image_of_mem _ hw) 2 fun t ht => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
    rw [mem_U1] at hv
    refine one_lt_card.2 ⟨v, ?_, g.mul e v, ?_, fun h => he1 ?_⟩
    · exact mem_filter.2 ⟨(mem_U1 g).2 hv, rfl⟩
    · refine mem_filter.2 ⟨(mem_U1 g).2 (by rw [Cub.nrm_mul, he, hv, one_mul]), ?_⟩
      rw [g.mul_assoc, g.mul_left_comm v, ← g.mul_assoc, he2, Cub.one_mul]
    · have := congrArg (fun z => g.mul z (g.adj v)) h
      simpa [g.mul_assoc, g.adj_mul_self hv] using this.symm
  refine Nat.le_of_mul_le_mul_right (c := (U1 g).card) ?_ U1_pos
  calc _ = 2 * ((univ.filter (Loc g (U2 g) A)).card * (U1 g).card) := by ring
    _ ≤ 2 * ((U2 g).card * (fr A A).card) := by gcongr
    _ = 2 * (U2 g).card * (fr A A).card := by ring
    _ ≤ _ := by rw [mul_comm (fr A A).card]; gcongr

/-! ### Split cubics -/

/-- The split cubic with roots `r`. -/
def spl (r : Vec3 K) : Cub K := ⟨-(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2)⟩

theorem eq_spl {r s t : K} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hr : g.ev r = 0)
    (hs : g.ev s = 0) (ht : g.ev t = 0) : g = spl ![r, s, t] := by
  obtain ⟨a, b, c⟩ := g
  simp only [Cub.ev] at hr hs ht
  have h1 : r ^ 2 + r * s + s ^ 2 + a * (r + s) + b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hrs) (by linear_combination hr - hs)
  have h2 : r ^ 2 + r * t + t ^ 2 + a * (r + t) + b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hrt) (by linear_combination hr - ht)
  obtain rfl : a = -(r + s + t) :=
    mul_left_cancel₀ (sub_ne_zero.2 hst) (by linear_combination h1 - h2)
  obtain rfl : b = r * s + r * t + s * t := by linear_combination h1
  obtain rfl : c = -(r * s * t) := by linear_combination hr
  rfl

variable {r : Vec3 K}

theorem ev_spl (i : Fin 3) : (spl r).ev (r i) = 0 := by
  fin_cases i <;> simp [spl, Cub.ev] <;> ring

theorem nrm_spl (x : Vec3 K) :
    (spl r).nrm x = Cub.val (r 0) x * Cub.val (r 1) x * Cub.val (r 2) x := by
  simp [spl, Cub.nrm, Cub.val]; ring

/-- The Vandermonde matrix. -/
def vdm (r : Vec3 K) : M3 K := of fun i j => r i ^ (j : ℕ)

theorem vdm_mulVec (x : Vec3 K) (i : Fin 3) : (vdm r *ᵥ x) i = Cub.val (r i) x := by
  simp [vdm, mulVec, dotProduct, Fin.sum_univ_three, Cub.val]; ring

theorem det_vdm (hr : Function.Injective r) : IsUnit (vdm r).det := by
  have h01 : r 1 - r 0 ≠ 0 := sub_ne_zero.2 (hr.ne (by decide))
  have h02 : r 2 - r 0 ≠ 0 := sub_ne_zero.2 (hr.ne (by decide))
  have h12 : r 2 - r 1 ≠ 0 := sub_ne_zero.2 (hr.ne (by decide))
  have : (vdm r).det = (r 1 - r 0) * (r 2 - r 0) * (r 2 - r 1) := by
    rw [det_fin_three]; simp [vdm]; ring
  rw [this]; exact (mul_ne_zero (mul_ne_zero h01 h02) h12).isUnit

theorem ext_spl (hr : Function.Injective r) {x y : Vec3 K}
    (h : ∀ i, Cub.val (r i) x = Cub.val (r i) y) : x = y := by
  have : vdm r *ᵥ x = vdm r *ᵥ y := funext fun i => by rw [vdm_mulVec, vdm_mulVec, h]
  simpa [mulVec_mulVec, nonsing_inv_mul _ (det_vdm hr)] using congrArg ((vdm r)⁻¹ *ᵥ ·) this

theorem exists_spl (hr : Function.Injective r) (c : Vec3 K) :
    ∃ x, ∀ i, Cub.val (r i) x = c i :=
  ⟨(vdm r)⁻¹ *ᵥ c, fun i => by rw [← vdm_mulVec, mulVec_mulVec, mul_nonsing_inv _ (det_vdm hr), one_mulVec]⟩

theorem mem_U2_spl (hr : Function.Injective r) {s : Vec3 K} (hs : (spl r).nrm s = 1)
    (h : ∀ i, IsSquare (Cub.val (r i) s)) : s ∈ U2 (spl r) := by
  choose c hc using h
  obtain ⟨w, hw⟩ := exists_spl hr c
  have hww : (spl r).mul w w = s := ext_spl hr fun i => by rw [Cub.val_mul _ (ev_spl i), hw, hc]
  have hn : (spl r).nrm w * (spl r).nrm w = 1 := by rw [← Cub.nrm_mul, hww, hs]
  refine mem_image.2 ⟨(spl r).nrm w • w, (mem_U1 _).2 ?_, ?_⟩
  · rw [Cub.nrm_smul]; linear_combination ((spl r).nrm w * (spl r).nrm w + 1) * hn
  · rw [Cub.mul_smul_left, Cub.mul_smul_right, smul_smul, hn, one_smul, hww]

theorem exists_inv_spl (hr : Function.Injective r) (h2 : (2 : K) ≠ 0) :
    ∃ e, (spl r).nrm e = 1 ∧ (spl r).mul e e = Cub.one ∧ e ≠ Cub.one := by
  obtain ⟨e, he⟩ := exists_spl hr ![1, -1, -1]
  refine ⟨e, by simp [nrm_spl, he], ext_spl hr fun i => ?_, fun h => h2 ?_⟩
  · rw [Cub.val_mul _ (ev_spl i), he]; fin_cases i <;> simp
  · have := he 1; rw [h] at this; simp at this; linear_combination this

end Field

end

end CubicKernel.Arith.En
