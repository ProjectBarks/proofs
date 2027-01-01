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

public import GapLabelling.Oper.Index

@[expose] public section

section
/-!
# Homotopy equivalences from contractible mapping cones

Purely algebraic. In a ring `A`, let `K` and `S` be orthogonal idempotents and `Δ` a
differential on `K + S` preserving `S`. If `Δ` is contracted up to a nilpotent error, the
block `S * Δ * K : K → S` has a homotopy inverse. Two such augmentations of the same `S`
give a homotopy equivalence between the augmenting complexes.
-/

namespace GapLabelling.Oper.Pert

variable {A : Type*} [Ring A]

/-- `x` maps the range of `p` into the range of `q`. -/
def Mp (p q x : A) : Prop := x * p = x ∧ q * x = x

theorem Mp.mul {p q r x y : A} (hx : Mp q r x) (hy : Mp p q y) : Mp p r (x * y) :=
  ⟨by rw [mul_assoc, hy.1], by rw [← mul_assoc, hx.2]⟩

theorem Mp.sub {p q x y : A} (hx : Mp p q x) (hy : Mp p q y) : Mp p q (x - y) :=
  ⟨by rw [sub_mul, hx.1, hy.1], by rw [mul_sub, hx.2, hy.2]⟩

theorem Mp.add {p q x y : A} (hx : Mp p q x) (hy : Mp p q y) : Mp p q (x + y) :=
  ⟨by rw [add_mul, hx.1, hy.1], by rw [mul_add, hx.2, hy.2]⟩

theorem Mp.neg {p q x : A} (hx : Mp p q x) : Mp p q (-x) :=
  ⟨by rw [neg_mul, hx.1], by rw [mul_neg, hx.2]⟩

theorem mp_compress {p q : A} (hp : p * p = p) (hq : q * q = q) (x : A) : Mp p q (q * x * p) :=
  ⟨by rw [mul_assoc, hp], by rw [← mul_assoc, ← mul_assoc, hq]⟩

theorem Mp.cross {p q r s x y : A} (hx : Mp r s x) (hy : Mp p q y) (h : r * q = 0) :
    x * y = 0 := by
  rw [← hx.1, ← hy.2, mul_assoc, ← mul_assoc r, h, zero_mul, mul_zero]

/-- The corrected homotopy. -/
def fixH (Q Δ H : A) (n : ℕ) : A := H * geo (Q - (Δ * H + H * Δ)) n

/-- A differential contracted up to a nilpotent error is contracted. -/
theorem contract_fixH {Q Δ H : A} (hQ : Q * Q = Q) (hΔ : Mp Q Q Δ) (hH : Mp Q Q H)
    (dd : Δ * Δ = 0) {n : ℕ} (hn : (Q - (Δ * H + H * Δ)) ^ n = 0) :
    Δ * fixH Q Δ H n + fixH Q Δ H n * Δ = Q := by
  unfold fixH
  set N := Q - (Δ * H + H * Δ) with hN
  have c : Δ * N = N * Δ := by
    have e1 : Δ * (Δ * H) = 0 := by rw [← mul_assoc, dd, zero_mul]
    have e2 : H * Δ * Δ = 0 := by rw [mul_assoc, dd, mul_zero]
    rw [hN, mul_sub, sub_mul, mul_add, add_mul, hΔ.1, hΔ.2, e1, e2, zero_add, add_zero,
      mul_assoc]
  have qn : Q * (1 - N) = Δ * H + H * Δ := by
    rw [mul_sub, mul_one, hN, mul_sub, hQ, mul_add, ← mul_assoc, ← mul_assoc, hΔ.2, hH.2,
      sub_sub_cancel]
  rw [mul_assoc H, ← intertwine_geo c, ← mul_assoc, ← mul_assoc, ← add_mul, ← qn, mul_assoc,
    geo, mul_neg_geom_sum, hn, sub_zero, mul_one]

/-- An operator lowering a finite filtration is nilpotent. -/
theorem pow_eq_zero_of_filt {N : A} (F : ℕ → A) (h0 : N * F 0 = 0)
    (hF : ∀ m, N * F (m + 1) = F m * (N * F (m + 1))) :
    ∀ m, N ^ (m + 1) * F m = 0
  | 0 => by rw [zero_add, pow_one, h0]
  | m + 1 => by
    rw [pow_succ, mul_assoc, hF m, ← mul_assoc, pow_eq_zero_of_filt F h0 hF m, zero_mul]

/-! ### Augmentations -/

/-- A differential `Δ` on `K + S` for which `S` is a subcomplex: the mapping cone of
`r : K → S`. -/
structure Aug (K S a D r Δ : A) : Prop where
  kk : K * K = K
  ss : S * S = S
  ks : K * S = 0
  sk : S * K = 0
  ma : Mp K K a
  mD : Mp S S D
  mr : Mp K S r
  eq : Δ = a + D + r
  dd : Δ * Δ = 0

/-- A homotopy inverse `G` of `r`. -/
structure Retr (K S a D r G T t : A) : Prop where
  mG : Mp S K G
  mT : Mp S S T
  mt : Mp K K t
  comm : a * G + G * D = 0
  left : a * t + t * a + G * r = K
  right : D * T + T * D + r * G = S

namespace Aug
variable {K S a D r Δ : A} (h : Aug K S a D r Δ)
include h

theorem kq : K * (K + S) = K := by rw [mul_add, h.kk, h.ks, add_zero]
theorem qk : (K + S) * K = K := by rw [add_mul, h.kk, h.sk, add_zero]
theorem sq : S * (K + S) = S := by rw [mul_add, h.ss, h.sk, zero_add]
theorem qs : (K + S) * S = S := by rw [add_mul, h.ss, h.ks, zero_add]
theorem qq : (K + S) * (K + S) = K + S := by rw [add_mul, h.kq, h.sq]

theorem kΔ : K * Δ = a := by
  rw [h.eq, mul_add, mul_add, h.ma.2, ← h.mD.2, ← mul_assoc, h.ks, zero_mul, add_zero,
    ← h.mr.2, ← mul_assoc, h.ks, zero_mul, add_zero]

theorem Δs : Δ * S = D := by
  rw [h.eq, add_mul, add_mul, h.mD.1, ← h.ma.1, mul_assoc, h.ks, mul_zero, zero_add,
    ← h.mr.1, mul_assoc, h.ks, mul_zero, add_zero]

theorem Δk : Δ * K = a + r := by
  rw [h.eq, add_mul, add_mul, h.ma.1, h.mr.1, ← h.mD.1, mul_assoc, h.sk, mul_zero, add_zero]

theorem sΔ : S * Δ = D + r := by
  rw [h.eq, mul_add, mul_add, h.mD.2, h.mr.2, ← h.ma.2, ← mul_assoc, h.sk, zero_mul, zero_add]

theorem mΔ : Mp (K + S) (K + S) Δ := by
  constructor
  · rw [mul_add, h.Δk, h.Δs, h.eq]; abel
  · rw [add_mul, h.kΔ, h.sΔ, h.eq]; abel

theorem anti : D * r + r * a = 0 := by
  have e : S * (Δ * Δ) * K = D * r + r * a := by
    rw [mul_assoc S, mul_assoc Δ, h.Δk, ← mul_assoc, h.sΔ, add_mul, mul_add, mul_add,
      h.mD.cross h.ma h.sk, h.mr.cross h.mr h.ks, zero_add, add_zero, add_comm]
  rw [← e, h.dd, mul_zero, zero_mul]

/-- A contraction of the cone gives a homotopy inverse. -/
theorem retr {Θ : A} (hΘ : Δ * Θ + Θ * Δ = K + S) :
    Retr K S a D r (K * Θ * S) (S * Θ * S) (K * Θ * K) := by
  have blk : ∀ p q : A, p * Δ * Θ * q + p * Θ * (Δ * q) = p * (K + S) * q := fun p q => by
    rw [← hΘ]; simp only [mul_add, add_mul, mul_assoc]
  have ka : ∀ x, a * (K * x) = a * x := fun x => by rw [← mul_assoc, h.ma.1]
  have ak : ∀ x, x * K * a = x * a := fun x => by rw [mul_assoc, h.ma.2]
  have sD : ∀ x, D * (S * x) = D * x := fun x => by rw [← mul_assoc, h.mD.1]
  have Ds : ∀ x, x * S * D = x * D := fun x => by rw [mul_assoc, h.mD.2]
  refine ⟨mp_compress h.ss h.kk _, mp_compress h.ss h.ss _, mp_compress h.kk h.kk _, ?_, ?_, ?_⟩
  · have e := blk K S
    rw [h.kq, h.ks, h.kΔ, h.Δs] at e
    rw [← mul_assoc a, ka, Ds, e]
  · have e := blk K K
    rw [h.kq, h.kk, h.kΔ, h.Δk, mul_add, ← add_assoc] at e
    rw [← mul_assoc a, ka, ak, mul_assoc (K * Θ), h.mr.2, e]
  · have e := blk S S
    rw [h.sq, h.ss, h.sΔ, h.Δs, add_mul D r, add_mul] at e
    rw [← mul_assoc D, sD, Ds, ← mul_assoc r, ← mul_assoc r, h.mr.1]; refine Eq.trans ?_ e; abel

end Aug

/-! ### Zig-zag -/

/-- A homotopy equivalence `f : C → K` with inverse `g`. -/
structure HtpyEq (K C a b f g u v : A) : Prop where
  mf : Mp C K f
  mg : Mp K C g
  mu : Mp K K u
  mv : Mp C C v
  cf : a * f = f * b
  cg : b * g = g * a
  left : a * u + u * a + f * g = K
  right : b * v + v * b + g * f = C

theorem zig_comm {a b D r G : A} (h1 : a * G + G * D = 0) (h2 : D * r + r * b = 0) :
    a * (G * r) = G * r * b := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left h1, neg_mul, mul_assoc,
    eq_neg_of_add_eq_zero_left h2, mul_neg, neg_neg, mul_assoc]

theorem zig_left {K S a D r inc G P T t : A} (hG : Mp S K G)
    (h1 : a * G + G * D = 0) (h2 : D * r + r * a = 0) (h3 : a * t + t * a + G * r = K)
    (h4 : D * T + T * D + inc * P = S) :
    a * (t - G * T * r) + (t - G * T * r) * a + G * inc * (P * r) = K := by
  have e1 : a * (G * T * r) = -(G * (D * T) * r) := by
    simp only [← mul_assoc, eq_neg_of_add_eq_zero_left h1, neg_mul]
  have e2 : G * T * r * a = -(G * (T * D) * r) := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_right h2, mul_neg]; simp only [mul_assoc]
  have e3 : G * inc * (P * r) = G * r - G * (D * T) * r - G * (T * D) * r := by
    rw [mul_assoc, ← mul_assoc inc, eq_sub_of_add_eq' h4, ← mul_assoc, mul_sub, hG.1, sub_mul,
      mul_add, add_mul, sub_add_eq_sub_sub]
  rw [mul_sub, sub_mul, e1, e2, e3, ← h3]; abel

theorem zig {K C S a b D r inc Δ₁ Δ₂ G T t P T₂ t₂ : A} (h₁ : Aug K S a D r Δ₁)
    (h₂ : Aug C S b D inc Δ₂) (R₁ : Retr K S a D r G T t) (R₂ : Retr C S b D inc P T₂ t₂) :
    HtpyEq K C a b (G * inc) (P * r) (t - G * T₂ * r) (t₂ - P * T * inc) :=
  ⟨R₁.mG.mul h₂.mr, R₂.mG.mul h₁.mr, R₁.mt.sub ((R₁.mG.mul R₂.mT).mul h₁.mr),
    R₂.mt.sub ((R₂.mG.mul R₁.mT).mul h₂.mr), zig_comm R₁.comm h₂.anti,
    zig_comm R₂.comm h₁.anti, zig_left R₁.mG R₁.comm h₁.anti R₁.left R₂.right,
    zig_left R₂.mG R₂.comm h₂.anti R₂.left R₁.right⟩

/-- The corrected homotopy lies in every subring containing the data. -/
theorem fixH_mem (B : Subring A) {Q Δ H : A} (hQ : Q ∈ B) (hΔ : Δ ∈ B) (hH : H ∈ B) (n : ℕ) :
    fixH Q Δ H n ∈ B :=
  mul_mem hH (sum_mem fun _ _ => pow_mem (sub_mem hQ (add_mem (mul_mem hΔ hH) (mul_mem hH hΔ))) _)

/-- An augmentation from a differential `X` along the contracted direction and a
differential `Y` across it. -/
theorem Aug.of_xy {K S X Y : A} (kk : K * K = K) (ss : S * S = S) (ks : K * S = 0)
    (sk : S * K = 0) (mX : Mp (K + S) S X) (mY : Mp (K + S) (K + S) Y) (hY : K * Y = Y * K)
    (xx : X * X = 0) (yy : Y * Y = 0) (xy : X * Y + Y * X = 0) :
    Aug K S (Y * K) (X * S + Y * S) (X * K) (X + Y) := by
  have hY' : S * Y = Y * S := by
    have := mY.1.trans mY.2.symm
    rw [mul_add, add_mul, hY] at this
    exact (add_left_cancel this).symm
  have xs : Mp S S (X * S) := ⟨by rw [mul_assoc, ss], by rw [← mul_assoc, mX.2]⟩
  have ys : Mp S S (Y * S) := ⟨by rw [mul_assoc, ss], by rw [← mul_assoc, hY', mul_assoc, ss]⟩
  refine ⟨kk, ss, ks, sk, ⟨by rw [mul_assoc, kk], by rw [← mul_assoc, hY, mul_assoc, kk]⟩,
    xs.add ys, ⟨by rw [mul_assoc, kk], by rw [← mul_assoc, mX.2]⟩, ?_, ?_⟩
  · conv_lhs => rw [← mX.1, ← mY.1, mul_add, mul_add]
    abel
  · rw [add_mul, mul_add, mul_add, xx, yy, zero_add, add_zero, xy]

/-- The defect of a homotopy contracting `X`. -/
theorem defect_xy {Q X Y H : A} (h : X * H + H * X = Q) :
    Q - ((X + Y) * H + H * (X + Y)) = -(Y * H + H * Y) := by
  rw [← h, add_mul, mul_add]; abel

end GapLabelling.Oper.Pert
end
