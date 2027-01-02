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

public import SuperApproximation.Return.NilCalc
public import SuperApproximation.Bounded.Layer
public import SuperApproximation.Return.NilLat
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# A `NilTower` for a nilpotent Lie algebra of matrices

Let `R ⊆ M_d(ℚ)` be a Lie algebra generating a nilpotent associative algebra and
`ρ : Γ →* SMat q₀ d` a representation. `exists_nilSys` chooses coordinates on the layers of the
lower central series `lcs R i`, the top ones being a prescribed map `ψ`. For every modulus
`Q`, `S.tower ρ hQ` is the `NilTower` in which `U i` consists of the `g` with `ρ g ≡ exp x`
modulo `Q` for some `x ∈ lcs R i` with `exp x` integral, and the coordinates of `g` are
`S.M i • co i x` modulo `Q`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset
open Shared (QMat QVec DvdS DvdV redV moduli)
open Expansion (sint SMat sqm)
open IsNilpotent (exp log)
open scoped commutatorElement

noncomputable section

variable {q₀ d r n Q : ℕ} {R : Submodule ℚ (QMat d)}

/-! ### Denominators of the logarithm and the exponential -/

/-- Coefficients of the logarithm. -/
def logC (k : ℕ) : ℚ := (-1 : ℚ) ^ (k + 1 + 1) / (k + 1 : ℕ)

/-- Coefficients of the exponential. -/
def expC (k : ℕ) : ℚ := ((k + 1).factorial : ℚ)⁻¹

/-- `x ∈ R` and `exp x` is integral. -/
def IU (q₀ : ℕ) (R : Submodule ℚ (QMat d)) (x : QMat d) : Prop := x ∈ R ∧ exp x ∈ mL q₀ d

theorem NilLie.exp_eq (h : NilLie R r) {x : QMat d} (hx : x ∈ R) :
    exp x - 1 = ∑ k ∈ range r, expC k • x ^ (k + 1) := by
  rw [← texp_eq_exp (h.pow_eq (mem_acs hx) (n := r + 1) (by omega)), Calculus.texp_eq,
    add_sub_cancel_left]; rfl

theorem NilLie.exp_pow (h : NilLie R r) {x : QMat d} (hx : x ∈ R) : (exp x - 1) ^ (r + 1) = 0 := by
  refine h.pow_eq ?_ (by omega)
  rw [h.exp_eq hx]
  have key : ∀ k, x ^ (k + 1) ∈ acs R 1 := fun k => by
   induction k with
   | zero => rw [zero_add, pow_one]; exact mem_acs hx
   | succ k ih => rw [pow_succ]; exact acs_anti (by omega) (mul_acs ih (mem_acs hx))
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (key k)

theorem NilLie.log_eq (h : NilLie R r) {x : QMat d} (hx : x ∈ R) :
    x = ∑ k ∈ range r, logC k • (exp x - 1) ^ (k + 1) := by
  conv_lhs => rw [← h.log_exp hx, ← tlog_eq_log (h.exp_pow hx), Calculus.tlog_eq]
  rfl

theorem NilLie.iu_neg (h : NilLie R r) {x : QMat d} (hx : IU q₀ R x) : IU q₀ R (-x) := by
  refine ⟨neg_mem hx.1, ?_⟩
  have h1 : (1 - exp x) ^ (r + 1) = 0 := by
    rw [← neg_sub, neg_pow, h.exp_pow hx.1, mul_zero]
  have h2 := geom_sum_mul_neg (1 - exp x) (r + 1)
  rw [h1, sub_zero, sub_sub_cancel] at h2
  have e : exp (-x) = ∑ k ∈ range (r + 1), (1 - exp x) ^ k := by
    rw [← one_mul (exp (-x))]; nth_rw 1 [← h2]; rw [mul_assoc, h.exp_mul_neg hx.1, mul_one]
  rw [e]
  exact sum_mem fun k _ => mL_pow (sub_mem mL_one hx.2) k

theorem NilLie.exists_log_bnd (h : NilLie R r) (q₀ : ℕ) : ∃ c : ℕ, 0 < c ∧
    ∀ m x y, IU q₀ R x → IU q₀ R y → InM (mL q₀ d) m (exp x - exp y) →
      InM (mL q₀ d) m (c • (x - y)) := by
  obtain ⟨c, hc, H⟩ := exists_poly_bnd q₀ d r logC
  refine ⟨c, hc, fun m x y hx hy hxy => ?_⟩
  rw [h.log_eq hx.1, h.log_eq hy.1]
  exact H m _ _ (sub_mem hx.2 mL_one) (sub_mem hy.2 mL_one) (by rwa [sub_sub_sub_cancel_right])

theorem NilLie.exists_exp_bnd (h : NilLie R r) (q₀ : ℕ) {b : ℕ} (hb : 0 < b) : ∃ c : ℕ, 0 < c ∧
    ∀ m x y, x ∈ R → y ∈ R → b • x ∈ mL q₀ d → b • y ∈ mL q₀ d →
      InM (mL q₀ d) m (b • (x - y)) → InM (mL q₀ d) m (c • (exp x - exp y)) := by
  obtain ⟨c, hc, H⟩ := exists_poly_bnd' q₀ d r b hb expC
  refine ⟨c, hc, fun m x y hx hy hx' hy' hxy => ?_⟩
  rw [← sub_sub_sub_cancel_right (exp x) (exp y) 1, h.exp_eq hx, h.exp_eq hy]
  exact H m x y hx' hy' hxy

theorem iu_zero : IU q₀ R 0 := ⟨zero_mem _, by rw [IsNilpotent.exp_zero]; exact mL_one⟩

/-! ### The system of coordinates -/

/-- The ranks of the layers, the top one being `n`. -/
def rk (n : ℕ) (D' : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => D' i

/-- Coordinates on the layers of the lower central series of `R`, with fixed scales `M` and
integral structure constants `C`. -/
structure NilSys (q₀ : ℕ) (R : Submodule ℚ (QMat d)) (r n : ℕ) where
  nil : NilLie R r
  D' : ℕ → ℕ
  L : ∀ i, LayC (lcs R i) (lcs R (i + 1)) (rk n D' i)
  M : ℕ → ℕ
  M_pos : ∀ i, 0 < M i
  bnd : ∀ i m x y, IU q₀ R x → IU q₀ R y → InM (mL q₀ d) m (exp x - exp y) →
    InM (vL q₀ (rk n D' i)) m (M i • (L i).co (x - y))
  C : ZBr (rk n D')
  C_eq : ∀ i, ∀ x ∈ lcs R i, ∀ y ∈ R,
    M (i + 1) • (L (i + 1)).co (brk x y) = bil (C i) (M i • (L i).co x) (M 0 • (L 0).co y)
  s : ℕ
  s_pos : 0 < s
  span : ∀ Q i, i + 1 < r → ∀ w : Lay Q ((rk n D') (i + 1)),
    ∃ (u : Fin ((rk n D') 0) → Lay Q (rk n D' i)) (v : Fin ((rk n D') 0) → Lay Q ((rk n D') 0)),
      ∑ j, bil (C i) (u j) (v j) = s • w

abbrev NilSys.D (S : NilSys q₀ R r n) : ℕ → ℕ := rk n S.D'

/-- The bracket in coordinates. -/
def rawC {D : ℕ → ℕ} (L : ∀ i, LayC (lcs R i) (lcs R (i + 1)) (D i)) (i : ℕ) (a : Fin (D i))
    (b : Fin (D 0)) : QVec (D (i + 1)) :=
  (L (i + 1)).co (brk ((L i).emb (Pi.single a 1)) ((L 0).emb (Pi.single b 1)))

theorem co_brk (h : NilLie R r) {D : ℕ → ℕ} (L : ∀ i, LayC (lcs R i) (lcs R (i + 1)) (D i))
    {i : ℕ} {x y : QMat d} (hx : x ∈ lcs R i) (hy : y ∈ R) (k : Fin (D (i + 1))) :
    (L (i + 1)).co (brk x y) k =
      ∑ a, ∑ b, (L i).co x a * (L 0).co y b * rawC L i a b k := by
  set x' := (L i).emb ((L i).co x)
  set y' := (L 0).emb ((L 0).co y)
  have hx' : x' ∈ lcs R i := (L i).emb_mem _
  have e : (L (i + 1)).co (brk x y) = (L (i + 1)).co (brk x' y') := by
    apply (L (i + 1)).co_eq
    rw [show brk x y - brk x' y' = brk (x - x') y + brk x' (y - y') by unfold brk; noncomm_ring]
    exact add_mem (brk_mem ((L i).sub_mem x hx) hy) (h.brk_lcs 1 i _ hx' _ ((L 0).sub_mem y hy))
  have e2 : ∀ u v, (L (i + 1)).co (brk ((L i).emb u) ((L 0).emb v)) k =
      ∑ a, ∑ b, u a * v b * rawC L i a b k := fun u v => by
    let f : QMat d →ₗ[ℚ] QMat d →ₗ[ℚ] QMat d := LinearMap.mk₂ ℚ brk
      (fun _ _ _ => by unfold brk; noncomm_ring)
      (fun _ _ _ => by unfold brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub])
      (fun _ _ _ => by unfold brk; noncomm_ring)
      (fun _ _ _ => by unfold brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub])
    change (L (i + 1)).co (f ((L i).emb u) ((L 0).emb v)) k = _
    conv_lhs => rw [vec_sum u, vec_sum v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      change v b * (u a * rawC L i a b k) = _; ring
  rw [e, e2]

/-- Empty coordinates on a trivial layer. -/
def LayC.triv {W W' : Submodule ℚ (QMat d)} (hW : W = ⊥) : LayC W W' 0 where
  co := 0
  emb := 0
  co_emb _ := Subsingleton.elim _ _
  emb_mem _ := zero_mem _
  co_zero _ _ := rfl
  sub_mem x hx := by rw [hW, Submodule.mem_bot] at hx; simp [hx]

/-- Chosen coordinates on layer `i`. -/
def layAt (h : NilLie R r) (i : ℕ) : Σ n, LayC (lcs R i) (lcs R (i + 1)) n :=
  if hi : i < r then ⟨_, (exists_layC (h.lcs_succ_le i)).choose_spec.some⟩
  else ⟨0, LayC.triv (h.lcs_bot (not_lt.1 hi))⟩

theorem exists_nilSys (h : NilLie R r) (q₀ : ℕ) (L0 : LayC (lcs R 0) (lcs R 1) n) :
    ∃ S : NilSys q₀ R r n, (S.L 0).co = L0.co := by
  let D' : ℕ → ℕ := fun i => (layAt h (i + 1)).1
  let D : ℕ → ℕ := rk n D'
  let L : ∀ i, LayC (lcs R i) (lcs R (i + 1)) (D i) := fun i =>
    match i with
    | 0 => L0
    | i + 1 => (layAt h (i + 1)).2
  have hD : ∀ i, r < i → D i = 0 := fun i hi => by
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    change (layAt h (i + 1)).1 = 0
    rw [layAt, dif_neg (by omega)]
  obtain ⟨c, hc, hlog⟩ := h.exists_log_bnd q₀
  obtain ⟨m, hm, hco⟩ := exists_common (ι := Fin (r + 1))
    (P := fun i m => Bnd (mL q₀ d) (vL q₀ (D i)) m (L i).co) (fun _ _ k h => h.mul k)
    fun i => exists_bnd_m vL_closed exists_vL_den _
  obtain ⟨k, hk, z, hz⟩ := clear_den fun t : (Σ i : Fin (r + 1), Fin (D i) × Fin (D 0) × Fin (D (i + 1))) =>
    rawC L t.1 t.2.1 t.2.2.1 t.2.2.2
  let C : ZBr D := fun i a b l => if hi : i < r + 1 then z ⟨⟨i, hi⟩, a, b, l⟩ else 0
  have hC : ∀ i a b l, (C i a b l : ℚ) = k * rawC L i a b l := fun i a b l => by
    by_cases hi : i < r + 1
    · simp only [C, dif_pos hi]; exact hz _
    · exact absurd l.2 (by have := hD (i + 1) (by omega); omega)
  let M : ℕ → ℕ := fun i => (c * m) ^ (i + 1) * k ^ i
  have hM : ∀ i, 0 < M i := fun i => by positivity
  have hCeq : ∀ i, ∀ x ∈ lcs R i, ∀ y ∈ R,
      M (i + 1) • (L (i + 1)).co (brk x y) = bil (C i) (M i • (L i).co x) (M 0 • (L 0).co y) := by
    intro i x hx y hy
    funext l
    simp only [bil, Pi.smul_apply, nsmul_eq_mul, co_brk h L hx hy, hC, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [M]; push_cast; ring
  obtain ⟨s, hs, hspan⟩ := ZBr.exists_span (r := r) C fun i _ => by
    rw [eq_top_iff]
    intro w _
    set w' : QVec (D (i + 1)) := (k : ℚ)⁻¹ • w
    have key : ∀ y ∈ lcs R (i + 1), (k : ℚ) • (L (i + 1)).co y ∈ Submodule.span ℚ
        (Set.range fun ij : Fin (D i) × Fin (D 0) => (fun l => (C i ij.1 ij.2 l : ℚ) : QVec _)) := by
      intro y hy
      refine brkS_ind (P := fun y => (k : ℚ) • (L (i + 1)).co y ∈ Submodule.span ℚ
        (Set.range fun ij : Fin (D i) × Fin (D 0) => (fun l => (C i ij.1 ij.2 l : ℚ) : QVec _)))
        (fun x hx y hy => ?_) (by simp) (fun x y hx hy => by
          rw [map_add, smul_add]; exact add_mem hx hy) (fun c x hx => by
          rw [map_smul, smul_comm]; exact Submodule.smul_mem _ c hx) hy
      have : (k : ℚ) • (L (i + 1)).co (brk x y) = ∑ a, ∑ b, ((L i).co x a * (L 0).co y b) •
          (fun l => (C i a b l : ℚ) : QVec _) := funext fun l => by
        simp only [Pi.smul_apply, smul_eq_mul, co_brk h L hx hy, Finset.sum_apply, hC, mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [this]
      exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
    have := key _ ((L (i + 1)).emb_mem w')
    rwa [(L (i + 1)).co_emb, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul] at this
  refine ⟨⟨h, D', L, M, hM, fun i Q x y hx hy hxy => ?_, C, hCeq, s, hs, hspan⟩, rfl⟩
  by_cases hi : i < r + 1
  · have := (hco ⟨i, hi⟩) Q _ (hlog Q x y hx hy hxy)
    rw [map_nsmul, ← mul_smul, mul_comm m c] at this
    have hd : c * m ∣ M i := (dvd_pow_self _ i.succ_ne_zero).mul_right _
    obtain ⟨t, ht⟩ := hd
    change InM _ _ (M i • _)
    rw [ht, mul_comm, mul_smul]
    exact this.nsmul t
  · have : IsEmpty (Fin (D i)) := by rw [hD i (by omega)]; infer_instance
    exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩

end

end ProductTheory.Ret
