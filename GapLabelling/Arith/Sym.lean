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

public import GapLabelling.Arith.Parity

@[expose] public section

section
/-!
# Offsets and symbolic quadratic expressions in them

The offsets `o i` for `i ≥ 2` are powers `θ ^ 3^i` of a real number `θ` that is a root of no
nonzero polynomial coming from a symbolic expression.
-/

noncomputable section

namespace GapLabelling.Arith

open GapLabelling.Shared Finset Polynomial

/-- Monomials of degree at most two in the offsets. -/
abbrev Mono : Type := Unit ⊕ (Fin 9 ⊕ Fin 9 × Fin 9)

/-- Symbolic expressions with coefficients in `𝒪`. -/
abbrev Sym : Type := Mono → Ord

def cst : Mono := .inl ()
def lin (i : Fin 9) : Mono := .inr (.inl i)
def qd (i j : Fin 9) : Mono := .inr (.inr (i, j))

/-- Exponent of `θ` in `o i`. -/
def ex (i : Fin 9) : ℕ := 3 ^ i.val

/-- Value of a monomial when `θ = t`. -/
def mval (t : ℝ) : Mono → ℝ
  | .inl _ => 1
  | .inr (.inl i) => if i.val < 2 then 0 else t ^ ex i
  | .inr (.inr (i, j)) => (if i.val < 2 then 0 else t ^ ex i) * (if j.val < 2 then 0 else t ^ ex j)

def expo : Mono → ℕ
  | .inl _ => 0
  | .inr (.inl i) => ex i
  | .inr (.inr (i, j)) => ex i + ex j

def live : Mono → Bool
  | .inl _ => true
  | .inr (.inl i) => 2 ≤ i.val
  | .inr (.inr (i, j)) => 2 ≤ i.val && 2 ≤ j.val

lemma mval_eq (t : ℝ) (m : Mono) : mval t m = if live m then t ^ expo m else 0 := by
  rcases m with _ | i | ⟨i, j⟩
  · simp [mval, live, expo]
  · by_cases h : i.val < 2 <;> simp [mval, live, expo, h, not_le.mpr, not_lt.mp]
  · by_cases h : i.val < 2 <;> by_cases h' : j.val < 2 <;>
      simp [mval, live, expo, h, h', pow_add]

lemma expo_zero : ∀ m : Mono, expo m = 0 → m = cst := by decide +kernel
lemma expo_ex : ∀ (k : Fin 9) (m : Mono), expo m = ex k → m = lin k := by decide +kernel

def poly (s : Sym) : ℝ[X] := ∑ m, monomial (expo m) (if live m then emb (s m) else 0)

lemma eval_poly (s : Sym) (t : ℝ) : (poly s).eval t = ∑ m, emb (s m) * mval t m := by
  rw [poly, eval_finsetSum]
  refine sum_congr rfl fun m _ => ?_
  rw [eval_monomial, mval_eq]; split_ifs <;> simp

lemma exists_theta : ∃ t : ℝ, ∀ s : Sym, (poly s).eval t = 0 → poly s = 0 := by
  have hc : (⋃ s : Sym, {t : ℝ | (poly s).eval t = 0 ∧ poly s ≠ 0}).Countable := by
    refine Set.countable_iUnion fun s => ?_
    by_cases h : poly s = 0
    · simp [h]
    · exact (finite_setOfPred_isRoot h).countable.mono fun t ht => ht.1
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ s : Sym, {t : ℝ | (poly s).eval t = 0 ∧ poly s ≠ 0} := by
    by_contra! h
    exact Set.not_countable_univ (hc.mono fun t _ => h t)
  exact ⟨t, fun s hs => by by_contra h; exact ht (Set.mem_iUnion.mpr ⟨s, hs, h⟩)⟩

def theta : ℝ := exists_theta.choose

/-- The chosen offsets. -/
def off : Off := fun i => mval theta (lin i)

lemma off_zero : off 0 = 0 := rfl
lemma off_one : off 1 = 0 := rfl

/-- Evaluation of a symbolic expression. -/
def ev : Sym →+ ℝ where
  toFun s := ∑ m, emb (s m) * mval theta m
  map_zero' := by simp
  map_add' s t := by simp [add_mul, sum_add_distrib]

lemma ev_apply (s : Sym) : ev s = ∑ m, emb (s m) * mval theta m := rfl

lemma coeff_poly (s : Sym) {m : Mono} (hm : ∀ m', expo m' = expo m → m' = m) (hl : live m) :
    (poly s).coeff (expo m) = emb (s m) := by
  rw [poly, finsetSum_coeff, sum_eq_single m]
  · simp [hl]
  · intro m' _ h
    rw [coeff_monomial_apply, ite_eq_right fun e => h (hm m' e)]
  · simp

lemma ev_eq_zero {s : Sym} (h : ev s = 0) : s cst = 0 ∧ ∀ k : Fin 9, 2 ≤ k.val → s (lin k) = 0 := by
  have hp : poly s = 0 := exists_theta.choose_spec s ((eval_poly s theta).trans h)
  have key : ∀ m, (∀ m', expo m' = expo m → m' = m) → live m → s m = 0 := fun m hm hl => by
    have := coeff_poly s hm hl
    rw [hp, coeff_zero] at this
    exact emb_eq_zero this.symm
  exact ⟨key cst expo_zero rfl, fun k hk => key (lin k) (expo_ex k) (by simpa [live, lin])⟩

/-! ### The functional -/

/-- `2Φ` on symbolic expressions. -/
def psi : Sym →+ ℤ where
  toFun s := 2 * lam (s cst) + ∑ i, lam (omul (tau i) (s (lin i)))
  map_zero' := by simp
  map_add' s t := by simp [omul_add, sum_add_distrib]; ring

lemma psi_apply (s : Sym) : psi s = 2 * lam (s cst) + ∑ i, lam (omul (tau i) (s (lin i))) := rfl

lemma tau_low : ∀ i : Fin 9, i.val < 2 → tau i = 0 := by decide +kernel

lemma psi_eq_zero {s : Sym} (h : ev s = 0) : psi s = 0 := by
  obtain ⟨h0, h1⟩ := ev_eq_zero h
  rw [psi_apply, h0, lam_zero, mul_zero, zero_add]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < 2
  · simp [tau_low i hi]
  · simp [h1 i (not_lt.mp hi)]

lemma psi_congr {s t : Sym} (h : ev s = ev t) : psi s = psi t := by
  have := psi_eq_zero (s := s - t) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

/-! ### Building blocks -/

@[simp] lemma ev_single (m : Mono) (x : Ord) : ev (Pi.single m x) = emb x * mval theta m := by
  rw [ev_apply, sum_eq_single m (fun m' _ h => by simp [h]) (by simp)]; simp

@[simp] lemma ev_cst (x : Ord) : ev (Pi.single cst x) = emb x := by
  rw [ev_single]; simp [cst, mval]

@[simp] lemma ev_lin (i : Fin 9) (x : Ord) : ev (Pi.single (lin i) x) = emb x * off i := ev_single _ _

@[simp] lemma ev_qd (i j : Fin 9) (x : Ord) :
    ev (Pi.single (qd i j) x) = emb x * (off i * off j) := ev_single _ _

@[simp] lemma psi_cst (x : Ord) : psi (Pi.single cst x) = 2 * lam x := by
  simp [psi_apply, cst, lin]

@[simp] lemma psi_lin (i : Fin 9) (x : Ord) : psi (Pi.single (lin i) x) = lam (omul (tau i) x) := by
  rw [psi_apply, sum_eq_single i (fun i' _ h => by simp [lin, h]) (by simp)]
  simp [cst, lin]

@[simp] lemma psi_qd (i j : Fin 9) (x : Ord) : psi (Pi.single (qd i j) x) = 0 := by
  simp [psi_apply, cst, lin, qd]

/-- `k (o i + a)(o j + b)`. -/
def sq (k : Ord) (i : Fin 9) (a : Ord) (j : Fin 9) (b : Ord) : Sym :=
  Pi.single cst (omul k (omul a b)) + Pi.single (lin i) (omul k b) + Pi.single (lin j) (omul k a)
    + Pi.single (qd i j) k

lemma ev_sq (k : Ord) (i : Fin 9) (a : Ord) (j : Fin 9) (b : Ord) :
    ev (sq k i a j b) = emb k * ((off i + emb a) * (off j + emb b)) := by
  simp only [sq, map_add, ev_cst, ev_lin, ev_qd, emb_mul]; ring

lemma psi_sq (k : Ord) (i : Fin 9) (a : Ord) (j : Fin 9) (b : Ord) :
    psi (sq k i a j b) = 2 * lam (omul k (omul a b)) + lam (omul (tau i) (omul k b))
      + lam (omul (tau j) (omul k a)) := by
  simp [sq]

end GapLabelling.Arith
end
end
