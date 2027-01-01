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

public import GapLabelling.Oper.Dbl

@[expose] public section

section
/-!
# A homotopy equivalence from the finite complex to the de Rham complex
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper.Pert

/-! ### Graded homotopy equivalences of three-term complexes -/

/-- A homotopy equivalence between the three-term complexes `(c, b)` and `(k, a)`, given
by its components. -/
structure HE3 {R : Type*} [Ring R] (k : Fin 3 → R) (a : Fin 2 → R) (c : Fin 3 → R)
    (b : Fin 2 → R) (B : Subring R) where
  f : Fin 3 → R
  g : Fin 3 → R
  u : Fin 2 → R
  v : Fin 2 → R
  mf : ∀ i, Mp (c i) (k i) (f i)
  mem : ∀ i, f i ∈ B
  cf : ∀ i, a i * f i.castSucc = f i.succ * b i
  cg : ∀ i, b i * g i.castSucc = g i.succ * a i
  l0 : u 0 * a 0 + f 0 * g 0 = k 0
  l1 : a 0 * u 0 + u 1 * a 1 + f 1 * g 1 = k 1
  l2 : a 1 * u 1 + f 2 * g 2 = k 2
  r0 : v 0 * b 0 + g 0 * f 0 = c 0
  r1 : b 0 * v 0 + v 1 * b 1 + g 1 * f 1 = c 1
  r2 : b 1 * v 1 + g 2 * f 2 = c 2

section
variable {Γ R : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ] [Ring R]

/-- A three-term complex sitting on the cells `o`, `o + ε`, `o + ε + ε`. -/
structure Line3 (w : Γ → ℤ) (ε o : Γ) (p α : Γ → R) (k : Fin 3 → R) (a : Fin 2 → R) : Prop where
  p0 : p o = k 0
  p1 : p (o + ε) = k 1
  p2 : p (o + ε + ε) = k 2
  a0 : α o = a 0
  a1 : α (o + ε) = a 1
  am : α (o - ε) = 0
  a2 : α (o + ε + ε) = 0
  only : ∀ j, p j ≠ 0 → j = o ∨ j = o + ε ∨ j = o + ε + ε
  w1 : w (o + ε) = w o + 1
  w2 : w (o + ε + ε) = w o + 2

namespace Line3
variable {w : Γ → ℤ} {ε o : Γ} {p α : Γ → R} {k : Fin 3 → R} {a : Fin 2 → R}
  (L : Line3 w ε o p α k a)
include L

theorem uniq {j : Γ} (c : Γ) (hc : p c ≠ 0) (e : w c = w j)
    (hj : j = o ∨ j = o + ε ∨ j = o + ε + ε) : c = j := by
  have := L.w1; have := L.w2
  rcases L.only c hc with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | rfl | omega

theorem htpy {u M N : Matrix Γ Γ R} {m0 m1 m2 : R}
    (h : shf ε α * u + u * shf ε α + M * N = shf 0 p)
    (e0 : (M * N) o o = m0) (e1 : (M * N) (o + ε) (o + ε) = m1)
    (e2 : (M * N) (o + ε + ε) (o + ε + ε) = m2) :
    u o (o + ε) * a 0 + m0 = k 0 ∧
    a 0 * u o (o + ε) + u (o + ε) (o + ε + ε) * a 1 + m1 = k 1 ∧
    a 1 * u (o + ε) (o + ε + ε) + m2 = k 2 := by
  have h0 := entry_htpy h o
  have h1 := entry_htpy h (o + ε)
  have h2 := entry_htpy h (o + ε + ε)
  rw [L.am, L.a0, L.p0, e0, zero_mul, zero_add] at h0
  rw [add_sub_cancel_right, L.a0, L.a1, L.p1, e1] at h1
  rw [add_sub_cancel_right, L.a1, L.a2, L.p2, e2, mul_zero, add_zero] at h2
  exact ⟨h0, h1, h2⟩

end Line3

theorem Mp.cast {p q p' q' x : R} (h : Mp p q x) (e : p = p') (e' : q = q') : Mp p' q' x :=
  e ▸ e' ▸ h

/-- Reading off the components of a homotopy equivalence. -/
theorem HE3.ofGrid {w : Γ → ℤ} {ε δ o o' : Γ} {p α q β : Γ → R} {k c : Fin 3 → R}
    {a b : Fin 2 → R} (L : Line3 w ε o p α k a) (L' : Line3 w δ o' q β c b)
    (hw : w o = w o') {f g u v : Matrix Γ Γ R}
    (H : HtpyEq (shf 0 p) (shf 0 q) (shf ε α) (shf δ β) f g u v) (hf : Hom w 0 f)
    {B : Subring R} (hB : ∀ i j, f i j ∈ B) :
    Nonempty (HE3 k a c b B) := by
  have w1 : w (o + ε) = w (o' + δ) := by rw [L.w1, L'.w1, hw]
  have w2 : w (o + ε + ε) = w (o' + δ + δ) := by rw [L.w2, L'.w2, hw]
  have fg : ∀ i j : Γ, w i = w j → (j = o' ∨ j = o' + δ ∨ j = o' + δ + δ) →
      (f * g) i i = f i j * g j i := fun i j e hj =>
    mul_apply_single (row_single H.mf hf fun c hc e' => L'.uniq c hc (e'.symm.trans e) hj)
  have gf : ∀ i j : Γ, w i = w j → (i = o ∨ i = o + ε ∨ i = o + ε + ε) →
      (g * f) j j = g j i * f i j := fun i j e hi =>
    mul_apply_single' (col_single H.mf hf fun c hc e' => L.uniq c hc (e'.trans e.symm) hi)
  obtain ⟨l0, l1, l2⟩ := L.htpy H.left (fg _ _ hw (Or.inl rfl)) (fg _ _ w1 (Or.inr (Or.inl rfl)))
    (fg _ _ w2 (Or.inr (Or.inr rfl)))
  obtain ⟨r0, r1, r2⟩ := L'.htpy H.right (gf _ _ hw (Or.inl rfl))
    (gf _ _ w1 (Or.inr (Or.inl rfl))) (gf _ _ w2 (Or.inr (Or.inr rfl)))
  have f0 := entry_comm H.cf o o'
  have f1 := entry_comm H.cf (o + ε) (o' + δ)
  have g0 := entry_comm H.cg o' o
  have g1 := entry_comm H.cg (o' + δ) (o + ε)
  rw [L.a0, L'.a0] at f0 g0
  rw [L.a1, L'.a1] at f1 g1
  exact ⟨{ f := ![f o o', f (o + ε) (o' + δ), f (o + ε + ε) (o' + δ + δ)]
           g := ![g o' o, g (o' + δ) (o + ε), g (o' + δ + δ) (o + ε + ε)]
           u := ![u o (o + ε), u (o + ε) (o + ε + ε)]
           v := ![v o' (o' + δ), v (o' + δ) (o' + δ + δ)]
           mf := Fin.forall_fin_succ.2 ⟨(entry_of_mp H.mf _ _).cast L'.p0 L.p0,
             Fin.forall_fin_two.2 ⟨(entry_of_mp H.mf _ _).cast L'.p1 L.p1,
               (entry_of_mp H.mf _ _).cast L'.p2 L.p2⟩⟩
           mem := Fin.forall_fin_succ.2 ⟨hB _ _, Fin.forall_fin_two.2 ⟨hB _ _, hB _ _⟩⟩
           cf := Fin.forall_fin_two.2 ⟨f0, f1⟩
           cg := Fin.forall_fin_two.2 ⟨g0, g1⟩
           l0 := l0, l1 := l1, l2 := l2, r0 := r0, r1 := r1, r2 := r2 }⟩

/-- Matrices with entries in a subring. -/
def entRing (B : Subring R) : Subring (Matrix Γ Γ R) where
  carrier := {M | ∀ i j, M i j ∈ B}
  mul_mem' ha hb i j := by
    rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (ha i k) (hb k j)
  one_mem' i j := by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' ha hb i j := add_mem (ha i j) (hb i j)
  zero_mem' _ _ := zero_mem B
  neg_mem' ha i j := neg_mem (ha i j)

theorem shf_mem {B : Subring R} (δ : Γ) {f : Γ → R} (h : ∀ j, f j ∈ B) :
    shf δ f ∈ entRing B := fun i j => by
  rw [shf_apply]; split_ifs
  · exact h j
  · exact zero_mem _

namespace Dir
variable {w : Γ → ℤ} (Z : Dir w R) {B : Subring R}

theorem K_mem (h : ∀ j, Z.p j ∈ B) : Z.K ∈ entRing B :=
  shf_mem _ fun j => by unfold pk; split_ifs; exacts [h j, zero_mem _]

theorem S_mem (h : ∀ j, Z.p j ∈ B) : Z.S ∈ entRing B :=
  shf_mem _ fun j => by unfold ps; split_ifs; exacts [zero_mem _, h j]

theorem G_mem (hp : ∀ j, Z.p j ∈ B) (hx : ∀ j, Z.x j ∈ B) (hy : ∀ j, Z.y j ∈ B)
    (hh : ∀ j, Z.h j ∈ B) (n : ℕ) : Z.K * Z.Θ n * Z.S ∈ entRing B :=
  mul_mem (mul_mem (Z.K_mem hp) (fixH_mem _ (add_mem (Z.K_mem hp) (Z.S_mem hp))
    (add_mem (shf_mem _ hx) (shf_mem _ hy)) (shf_mem _ hh) n)) (Z.S_mem hp)

theorem r_mem (hp : ∀ j, Z.p j ∈ B) (hx : ∀ j, Z.x j ∈ B) : Z.r ∈ entRing B :=
  mul_mem (shf_mem _ hx) (Z.K_mem hp)

end Dir

end

theorem zlrl {R : Type*} [Ring R] (x y : R) : x * 0 = 0 * y := by rw [mul_zero, zero_mul]
theorem zllr {R : Type*} [Ring R] (y x : R) : 0 * y = x * 0 := by rw [mul_zero, zero_mul]

namespace Dbl
variable {R : Type*} [Ring R] (Z : Dbl R) (hZ : Z.Ok)

theorem S_eq : (Z.cD hZ).S = (Z.rD hZ).S := shf_congr rfl (gd16 (Q := fun j => (Z.cD hZ).ps j = (Z.rD hZ).ps j)
    rfl rfl rfl rfl
    rfl rfl rfl rfl
    rfl rfl rfl rfl
    rfl rfl rfl rfl
)

theorem DX_eq : (Z.cD hZ).X * (Z.cD hZ).S = (Z.rD hZ).Y * (Z.rD hZ).S := by
  rw [Dir.X, Dir.Y, Dir.S, Dir.S, shf_mul_dgl, shf_mul_dgl]
  exact shf_congr rfl (gd16 (Q := fun j => Z.cx j * (Z.cD hZ).ps j = Z.ry j * (Z.rD hZ).ps j)
    rfl (zllr _ _) (zllr _ _) rfl
    (zlrl _ _) rfl rfl rfl
    (zlrl _ _) rfl rfl rfl
    (zlrl _ _) rfl rfl rfl
)

theorem DY_eq : (Z.cD hZ).Y * (Z.cD hZ).S = (Z.rD hZ).X * (Z.rD hZ).S := by
  rw [Dir.X, Dir.Y, Dir.S, Dir.S, shf_mul_dgl, shf_mul_dgl]
  exact shf_congr rfl (gd16 (Q := fun j => Z.cy j * (Z.cD hZ).ps j = Z.rx j * (Z.rD hZ).ps j)
    rfl (zllr _ _) (zllr _ _) (zllr _ _)
    (zlrl _ _) rfl rfl rfl
    (zlrl _ _) rfl rfl rfl
    rfl rfl rfl rfl
)

theorem rL : Line3 wt ((0, 1) : Gd) ((0, 1) : Gd) (Z.rD hZ).pk (fun j => Z.ry j * (Z.rD hZ).pk j) Z.k Z.dk where
  p0 := rfl
  p1 := rfl
  p2 := rfl
  a0 := (hZ.dk_maps 0).1
  a1 := (hZ.dk_maps 1).1
  am := mul_zero _
  a2 := zero_mul _
  only := gd16 (Q := fun j => (Z.rD hZ).pk j ≠ 0 → j = ((0, 1) : Gd) ∨ j = ((0, 1) : Gd) + ((0, 1) : Gd) ∨ j = ((0, 1) : Gd) + ((0, 1) : Gd) + ((0, 1) : Gd))
    (fun h => absurd rfl h) (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl))
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  w1 := rfl
  w2 := rfl

theorem ra : (Z.rD hZ).a = shf ((0, 1) : Gd) fun j => Z.ry j * (Z.rD hZ).pk j := shf_mul_dgl _ _ _

theorem cL : Line3 wt ((1, 0) : Gd) ((1, 0) : Gd) (Z.cD hZ).pk (fun j => Z.cy j * (Z.cD hZ).pk j) Z.c Z.b where
  p0 := rfl
  p1 := rfl
  p2 := rfl
  a0 := (hZ.b_maps 0).1
  a1 := (hZ.b_maps 1).1
  am := mul_zero _
  a2 := zero_mul _
  only := gd16 (Q := fun j => (Z.cD hZ).pk j ≠ 0 → j = ((1, 0) : Gd) ∨ j = ((1, 0) : Gd) + ((1, 0) : Gd) ∨ j = ((1, 0) : Gd) + ((1, 0) : Gd) + ((1, 0) : Gd))
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun _ => Or.inl rfl) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun _ => Or.inr (Or.inl rfl)) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun _ => Or.inr (Or.inr rfl)) (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
  w1 := rfl
  w2 := rfl

theorem ca : (Z.cD hZ).a = shf ((1, 0) : Gd) fun j => Z.cy j * (Z.cD hZ).pk j := shf_mul_dgl _ _ _

theorem D_eq : (Z.cD hZ).D = (Z.rD hZ).D := by
  rw [Dir.D, Dir.D, DX_eq, DY_eq, add_comm]

theorem zig_cast {A : Type*} [Ring A] {K C S S' a b D D' r inc Δ₁ Δ₂ G T t P T₂ t₂ : A}
    (eS : S' = S) (eD : D' = D) (h₁ : Aug K S a D r Δ₁)
    (h₂ : Aug C S' b D' inc Δ₂) (R₁ : Retr K S a D r G T t) (R₂ : Retr C S' b D' inc P T₂ t₂) :
    HtpyEq K C a b (G * inc) (P * r) (t - G * T₂ * r) (t₂ - P * T * inc) := by
  subst eS eD; exact zig h₁ h₂ R₁ R₂

structure In (B : Subring R) : Prop where
  k : ∀ i, Z.k i ∈ B
  dk : ∀ i, Z.dk i ∈ B
  s : ∀ i l, Z.s i l ∈ B
  d : ∀ i l, Z.d i l ∈ B
  r : ∀ i, Z.r i ∈ B
  e : ∀ i l, Z.e i l ∈ B
  hr : ∀ i, Z.hr i ∈ B
  he : ∀ i l, Z.he i l ∈ B
  c : ∀ i, Z.c i ∈ B
  b : ∀ i, Z.b i ∈ B
  inc : ∀ i, Z.inc i ∈ B
  pr : ∀ i, Z.pr i ∈ B
  h : ∀ i l, Z.h i l ∈ B

theorem rp_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.rp j ∈ B :=
  gd16 (Q := fun j => Z.rp j ∈ B)
    (zero_mem _) (hB.k 0) (hB.k 1) (hB.k 2)
    (zero_mem _) (hB.s 0 0) (hB.s 0 1) (hB.s 0 2)
    (zero_mem _) (hB.s 1 0) (hB.s 1 1) (hB.s 1 2)
    (zero_mem _) (hB.s 2 0) (hB.s 2 1) (hB.s 2 2)

theorem rx_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.rx j ∈ B :=
  gd16 (Q := fun j => Z.rx j ∈ B)
    (zero_mem _) (neg_mem (hB.r 0)) (hB.r 1) (neg_mem (hB.r 2))
    (zero_mem _) (neg_mem (hB.e 0 0)) (hB.e 0 1) (neg_mem (hB.e 0 2))
    (zero_mem _) (neg_mem (hB.e 1 0)) (hB.e 1 1) (neg_mem (hB.e 1 2))
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)

theorem ry_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.ry j ∈ B :=
  gd16 (Q := fun j => Z.ry j ∈ B)
    (zero_mem _) (hB.dk 0) (hB.dk 1) (zero_mem _)
    (zero_mem _) (hB.d 0 0) (hB.d 0 1) (zero_mem _)
    (zero_mem _) (hB.d 1 0) (hB.d 1 1) (zero_mem _)
    (zero_mem _) (hB.d 2 0) (hB.d 2 1) (zero_mem _)

theorem rh_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.rh j ∈ B :=
  gd16 (Q := fun j => Z.rh j ∈ B)
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    (zero_mem _) (neg_mem (hB.hr 0)) (hB.hr 1) (neg_mem (hB.hr 2))
    (zero_mem _) (neg_mem (hB.he 0 0)) (hB.he 0 1) (neg_mem (hB.he 0 2))
    (zero_mem _) (neg_mem (hB.he 1 0)) (hB.he 1 1) (neg_mem (hB.he 1 2))

theorem cp_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.cp j ∈ B :=
  gd16 (Q := fun j => Z.cp j ∈ B)
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    (hB.c 0) (hB.s 0 0) (hB.s 0 1) (hB.s 0 2)
    (hB.c 1) (hB.s 1 0) (hB.s 1 1) (hB.s 1 2)
    (hB.c 2) (hB.s 2 0) (hB.s 2 1) (hB.s 2 2)

theorem cx_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.cx j ∈ B :=
  gd16 (Q := fun j => Z.cx j ∈ B)
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    (hB.inc 0) (hB.d 0 0) (hB.d 0 1) (zero_mem _)
    (hB.inc 1) (hB.d 1 0) (hB.d 1 1) (zero_mem _)
    (hB.inc 2) (hB.d 2 0) (hB.d 2 1) (zero_mem _)

theorem cy_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.cy j ∈ B :=
  gd16 (Q := fun j => Z.cy j ∈ B)
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    (hB.b 0) (neg_mem (hB.e 0 0)) (hB.e 0 1) (neg_mem (hB.e 0 2))
    (hB.b 1) (neg_mem (hB.e 1 0)) (hB.e 1 1) (neg_mem (hB.e 1 2))
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)

theorem ch_mem {B : Subring R} (hB : Z.In B) : ∀ j, Z.ch j ∈ B :=
  gd16 (Q := fun j => Z.ch j ∈ B)
    (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    (zero_mem _) (hB.pr 0) (hB.h 0 0) (hB.h 0 1)
    (zero_mem _) (hB.pr 1) (hB.h 1 0) (hB.h 1 1)
    (zero_mem _) (hB.pr 2) (hB.h 2 0) (hB.h 2 1)

/-- The zig-zag gives a homotopy equivalence from `c` to `k`. -/
theorem he3 (hZ : Z.Ok) {B : Subring R} (hB : Z.In B) : Nonempty (HE3 Z.k Z.dk Z.c Z.b B) := by
  have H := zig_cast (Z.S_eq hZ) (Z.D_eq hZ) (Z.rD hZ).aug (Z.cD hZ).aug
    ((Z.rD hZ).retr (n := 4) fun j => ZMod.val_lt j.1)
    ((Z.cD hZ).retr (n := 4) fun j => ZMod.val_lt j.2)
  rw [Z.ra hZ, Z.ca hZ] at H
  exact HE3.ofGrid (Z.rL hZ) (Z.cL hZ) rfl H (((Z.rD hZ).homG 4).mul (Z.cD hZ).homr rfl)
    (mul_mem ((Z.rD hZ).G_mem (Z.rp_mem hB) (Z.rx_mem hB) (Z.ry_mem hB) (Z.rh_mem hB) 4)
      ((Z.cD hZ).r_mem (Z.cp_mem hB) (Z.cx_mem hB)))

end Dbl
end GapLabelling.Oper.Pert
end
