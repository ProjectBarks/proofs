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

public import FunctionFieldKernel.Lattice.Loc
public import FunctionFieldKernel.Lattice.Arith

/-!
# Comparing coordinates with matrices, and uniformly short vectors
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace LatticeAction

open KernelCore KernelCore.Trees
open StrongApproximation (Low natDegree_low)
open KernelCore.Algebra (Q coord ofCoord coord_ofCoord coord_smul ext_coord bas sum_bas gram
  trd_mul_bas gram_ne_zero InR)

section Cmp

variable {k : Type} [Field k] (K : Type) [Field K] [DVal K] [_root_.Algebra k K] {a b : k}

/-- `c` has exponent at most `t` in `K`. -/
def KB (t : ℤ) (c : k) : Prop := Bd t (algebraMap k K c)

/-- Every coordinate of `x` has exponent at most `t` in `K`. -/
def QB (t : ℤ) (x : Q k a b) : Prop := ∀ j, KB K t (coord x j)

/-- The exponent of `c` in `K`. -/
def kx (c : k) : ℤ := ex (algebraMap k K c)

variable {K}

theorem alg_ne' {c : k} (hc : c ≠ 0) : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc

theorem kb_kx (c : k) : KB K (kx K c) c := bd_ex _

theorem KB.mono {t t' : ℤ} {c : k} (h : KB K t c) (ht : t ≤ t') : KB K t' c := Bd.mono h ht

theorem KB.mul {t t' : ℤ} {c d : k} (h : KB K t c) (h' : KB K t' d) : KB K (t + t') (c * d) := by
  unfold KB; rw [map_mul]; exact Bd.mul h h'

theorem kb_iff {t : ℤ} {c : k} (hc : c ≠ 0) : KB K t c ↔ kx K c ≤ t := bd_iff (alg_ne' hc)

theorem kb_zero (t : ℤ) : KB K t (0 : k) := by unfold KB; rw [map_zero]; exact bd_zero t

theorem kx_mul {c d : k} (hc : c ≠ 0) (hd : d ≠ 0) : kx K (c * d) = kx K c + kx K d := by
  unfold kx; rw [map_mul]; exact ex_mul (alg_ne' hc) (alg_ne' hd)

theorem kx_inv (c : k) : kx K c⁻¹ = -kx K c := by unfold kx; rw [map_inv₀]; exact ex_inv _

theorem kx_pow (c : k) (n : ℕ) : kx K (c ^ n) = n * kx K c := by
  unfold kx; rw [map_pow]; exact ex_pow _ _

theorem QB.mono {t t' : ℤ} {x : Q k a b} (h : QB K t x) (ht : t ≤ t') : QB K t' x :=
  fun j => (h j).mono ht

theorem QB.smul {t t' : ℤ} {c : k} {x : Q k a b} (hc : KB K t c) (h : QB K t' x) :
    QB K (t + t') (c • x) := fun j => by rw [coord_smul]; exact hc.mul (h j)

theorem exists_common_bound {ι : Type} [Fintype ι] (P : ι → ℕ → Prop)
    (hm : ∀ i m n, m ≤ n → P i m → P i n) (h : ∀ i, ∃ n, P i n) : ∃ n, ∀ i, P i n := by
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun i => hm i _ _ (Finset.le_sup (Finset.mem_univ i)) (hf i)⟩

theorem exists_mbd_nat (A : M2 K) : ∃ n : ℕ, MBd n A :=
  let ⟨n, hn⟩ := exists_mbd A; ⟨n.toNat, hn.mono (Int.self_le_toNat n)⟩

theorem mbd_sum {ι : Type} (s : Finset ι) {t : ℤ} (f : ι → M2 K) (h : ∀ i, MBd t (f i)) :
    MBd t (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MBd t) (fun _ _ => MBd.add) (mbd_zero t) fun i _ => h i

/-- Coordinates and matrix entries are bounded in terms of each other. -/
theorem exists_cmp [NeZero (2 : k)] (ha : a ≠ 0) (hb : b ≠ 0) (ρ : Q k a b →ₐ[k] M2 K)
    (htr : ∀ x, tr (ρ x) = algebraMap k K (trd x)) :
    ∃ n : ℕ, ∀ (t : ℤ) (x : Q k a b), (QB K t x → MBd (t + n) (ρ x)) ∧
      (MBd t (ρ x) → QB K (t + n) x) := by
  obtain ⟨n, hn⟩ := exists_common_bound
    (fun j n => MBd n (ρ (bas j)) ∧ MBd n (ρ ((gram a b j)⁻¹ • bas j)))
    (fun _ _ _ h h' => ⟨h'.1.mono (by exact_mod_cast h), h'.2.mono (by exact_mod_cast h)⟩)
    fun j => let ⟨n, hn⟩ := exists_mbd_nat (ρ (bas j))
      let ⟨m, hm⟩ := exists_mbd_nat (ρ ((gram a b j)⁻¹ • bas j))
      ⟨n + m, hn.mono (by omega), hm.mono (by omega)⟩
  refine ⟨n, fun t x => ⟨fun h => ?_, fun h j => ?_⟩⟩
  · rw [← sum_bas x, map_sum]
    refine mbd_sum _ _ fun j => ?_
    rw [map_smul, ← algebraMap_smul K]
    exact mbd_smul_of_le (h j) (hn j).1
  · have := (h.mul (hn j).2).tr
    rwa [← map_mul, htr, mul_smul_comm, KernelCore.Algebra.trd_smul, trd_mul_bas,
      inv_mul_cancel_left₀ (gram_ne_zero ha hb j)] at this

end Cmp

/-! ### The box -/

variable {k : Type} [Field k] [FFld k] [RatF k] {a b : k}

/-- Four polynomials of degree below `N`. -/
abbrev Box (k : Type) [Field k] [FFld k] (N : ℕ) : Type := Fin 4 → Low (Fq k) N

theorem card_box (N : ℕ) : Nat.card (Box k N) = qcard k ^ (4 * N) := by
  rw [Nat.card_fun, Nat.card_congr (Polynomial.degreeLTEquiv (Fq k) N).toEquiv, Nat.card_fun]
  simp [qcard, ← pow_mul, mul_comm]

/-- The quaternion with the given short coordinates. -/
def boxQ {N : ℕ} (z : Box k N) : Q k a b := ofCoord fun j => up (ofPoly (z j : Polynomial (Fq k)))

theorem boxQ_inj {N : ℕ} : Function.Injective (boxQ (k := k) (a := a) (b := b) (N := N)) := by
  intro z w h
  funext j
  have := congrArg (fun x => coord x j) h
  simp only [boxQ, coord_ofCoord] at this
  exact Subtype.ext ((RatF.poly (k := k)).injective (OInt.coe_injective this))

theorem inR_boxQ {N : ℕ} (z : Box k N) (j : Fin 4) :
    InR (OInt k) (coord (boxQ z : Q k a b) j) := ⟨ofPoly (z j : Polynomial (Fq k)), by
      rw [boxQ, coord_ofCoord]⟩

theorem qb_boxQ {K : Type} [Field K] [DVal K] [_root_.Algebra k K] {N : ℕ} {t : ℤ}
    (h : ∀ x : OInt k, x ≠ 0 → pdeg x ≤ N → kx K (up x) ≤ t) (z : Box k N) :
    QB K t (boxQ z : Q k a b) := fun j => by
  rw [boxQ, coord_ofCoord]
  by_cases h0 : (ofPoly (z j : Polynomial (Fq k)) : OInt k) = 0
  · rw [h0, up, map_zero]; exact kb_zero t
  · exact (kb_iff (up_ne h0)).2 (h _ h0 (by rw [pdeg, toPoly_ofPoly]; exact natDegree_low _))

/-! ### Short vectors -/

section Short

variable {K₁ K₂ : Type} [Field K₁] [DVal K₁] [_root_.Algebra k K₁]
  [Field K₂] [DVal K₂] [_root_.Algebra k K₂]

theorem exp_lt {d e₁ e₂ c m : ℕ} (hc : d * e₁ + d + e₂ + 1 = c) (hm : c ≤ m) :
    d * (2 * (2 * (m + e₁) - 2 * 0 + 1)) + 2 * (2 * (m + e₂) - 2 * c + 1) < 4 * (m * d + m) := by
  rw [show 2 * (m + e₁) - 2 * 0 + 1 = 2 * m + 2 * e₁ + 1 by omega,
    show 2 * (m + e₂) - 2 * c + 1 = 2 * (m - c) + 2 * e₂ + 1 by omega]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, ← hc]
  ring_nf
  omega

/-- **Uniformly short vectors.** `K₁` is the place of `p`, with `q ^ d` residues, and `K₂`
is `∞`. For every pair of vertices there is a nonzero multiple of a short quaternion in the
lattice of the first vertex and, up to a fixed constant, in the lattice of the second. -/
theorem exists_short (ρ₁ : Q k a b →ₐ[k] M2 K₁) (ρ₂ : Q k a b →ₐ[k] M2 K₂) {n₁ n₂ d : ℕ}
    (h₁ : ∀ t x, QB K₁ t x → MBd (t + n₁) (ρ₁ x)) (h₂ : ∀ t x, QB K₂ t x → MBd (t + n₂) (ρ₂ x))
    (hq₁ : qres K₁ = qcard k ^ d) (hq₂ : qres K₂ = qcard k)
    (hi₁ : ∀ x : OInt k, x ≠ 0 → kx K₁ (up x) ≤ 0)
    (hi₂ : ∀ x : OInt k, x ≠ 0 → kx K₂ (up x) = pdeg x)
    {p r : k} (hp : p ≠ 0) (hr : r ≠ 0) (hp₁ : kx K₁ p = -1) (hp₂ : kx K₂ p = d) :
    ∃ c : ℕ, ∀ (x₁ : Vert K₁) (x₂ : Vert K₂), ∃ (m : ℕ) (z : Q k a b),
      (∀ j, InR (OInt k) (coord z j)) ∧ z ≠ 0 ∧
      MBd 0 (mat (nrep x₁)⁻¹ * ρ₁ ((r * (p ^ m)⁻¹) • z)) ∧
      MBd c (mat (nrep x₂)⁻¹ * ρ₂ ((r * (p ^ m)⁻¹) • z)) := by
  obtain ⟨e₁, he₁⟩ : ∃ e : ℕ, kx K₁ r + n₁ ≤ e := ⟨(kx K₁ r + n₁).toNat, Int.self_le_toNat _⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℕ, kx K₂ r + n₂ ≤ e := ⟨(kx K₂ r + n₂).toNat, Int.self_le_toNat _⟩
  refine ⟨d * e₁ + d + e₂ + 1, fun x₁ x₂ => ?_⟩
  generalize hc : d * e₁ + d + e₂ + 1 = c
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : ℕ, dst (root K₁) x₁ ≤ m ∧ dst (root K₂) x₂ + c ≤ m :=
    ⟨dst (root K₁) x₁ + dst (root K₂) x₂ + c, by omega, by omega⟩
  have hpm : p ^ m ≠ 0 := pow_ne_zero _ hp
  have hs : r * (p ^ m)⁻¹ ≠ 0 := mul_ne_zero hr (inv_ne_zero hpm)
  let y : Box k (m * d + m) → Q k a b := fun z => (r * (p ^ m)⁻¹) • boxQ z
  have k₁ : kx K₁ (r * (p ^ m)⁻¹) = kx K₁ r + m := by
    rw [kx_mul hr (inv_ne_zero hpm), kx_inv, kx_pow, hp₁]; ring
  have k₂ : kx K₂ (r * (p ^ m)⁻¹) = kx K₂ r - (m * d : ℕ) := by
    rw [kx_mul hr (inv_ne_zero hpm), kx_inv, kx_pow, hp₂]; push_cast; ring
  have c₁ := col_lat x₁ 0 (m + e₁) (by omega) (fun z => ρ₁ (y z)) fun z => by
    have := h₁ _ _ (QB.smul (kb_kx (K := K₁) (r * (p ^ m)⁻¹))
      (qb_boxQ (a := a) (b := b) (t := 0) (fun x hx _ => hi₁ x hx) z))
    exact this.mono (by rw [k₁] at *; push_cast; omega)
  have c₂ := col_lat x₂ c (m + e₂) (by omega) (fun z => ρ₂ (y z)) fun z => by
    have := h₂ _ _ (QB.smul (kb_kx (K := K₂) (r * (p ^ m)⁻¹))
      (qb_boxQ (a := a) (b := b) (t := (m * d + m : ℕ))
        (fun x hx hd => by rw [hi₂ x hx]; exact_mod_cast hd) z))
    exact this.mono (by rw [k₂] at *; push_cast at *; omega)
  obtain ⟨z, w, hzw, g₁, g₂⟩ := (c₁.and c₂).exists_ne (by
    rw [card_box, hq₁, hq₂, ← pow_mul, ← pow_add]
    exact Nat.pow_lt_pow_right (by have := five_le_qcard k; omega) (exp_lt hc (by omega)))
  refine ⟨m, boxQ z - boxQ w, fun j => ?_, sub_ne_zero.2 (mt (fun h => boxQ_inj h) hzw), ?_, ?_⟩
  · rw [KernelCore.Algebra.coord_sub]; exact (inR_boxQ z j).sub (inR_boxQ w j)
  · rw [smul_sub, map_sub]; exact g₁
  · rw [smul_sub, map_sub]; exact g₂

end Short

end LatticeAction

end
