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

public import SuperApproximation.Return.Return

/-!
# Building `NilTower` and `RetData`

* `ZBr`: integral structure constants of the brackets between consecutive layers. If each
  layer is spanned over `ℚ` by brackets, fixed constants `s, t` work modulo every `Q`.
* `retData_of`: the deduction for a thickened modulus. Covers are taken at `thick κ q`,
  which adds `κ` to every exponent of `q`; for the exact divisor `r` of `q` that is covered,
  the user supplies a tower and three elementary bounds.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared Finset
open scoped commutatorElement

/-! ### Brackets from structure constants -/

/-- The bilinear map with structure constants `C`. -/
def bil {R : Type*} [CommRing R] {a b d : ℕ} (C : Fin a → Fin b → Fin d → ℤ)
    (u : Fin a → R) (v : Fin b → R) : Fin d → R :=
  fun k => ∑ i, ∑ j, u i * v j * C i j k

theorem bil_smul {Q a b d : ℕ} (C : Fin a → Fin b → Fin d → ℤ) (m n : ℕ) (u : Lay Q a)
    (v : Lay Q b) : bil C (m • u) (n • v) = (m * n) • bil C u v := by
  funext k
  simp only [bil, Pi.smul_apply, nsmul_eq_mul, mul_sum, Nat.cast_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem bil_cast {R : Type*} [CommRing R] {a b d : ℕ} (C : Fin a → Fin b → Fin d → ℤ)
    (u : Fin a → ℤ) (v : Fin b → ℤ) (k : Fin d) :
    bil C (fun i => (u i : R)) (fun j => (v j : R)) k = ((bil C u v k : ℤ) : R) := by
  simp [bil]

/-- Clearing denominators in a finite family of rationals. -/
theorem clear_den {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = m * f i := by
  have key : ∀ i, ∃ g : ℤ, (g : ℚ) = (∏ i, (f i).den : ℕ) * f i := fun i => by
    obtain ⟨z, hz⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
    refine ⟨(f i).num * z, ?_⟩
    rw [hz]; push_cast
    rw [mul_right_comm ((f i).den : ℚ), Rat.den_mul_eq_num]
  choose g hg using key
  exact ⟨_, prod_pos fun i _ => (f i).den_pos, g, hg⟩

/-- If the brackets of basis vectors span over `ℚ`, then for a fixed `m` every multiple of
`m` is a sum of `b` brackets over `ℤ`. -/
theorem exists_comb {a b d : ℕ} (C : Fin a → Fin b → Fin d → ℤ)
    (h : Submodule.span ℚ (Set.range fun ij : Fin a × Fin b =>
      (fun k => (C ij.1 ij.2 k : ℚ) : Fin d → ℚ)) = ⊤) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : Fin d → ℤ, ∃ u : Fin b → Fin a → ℤ,
      ∑ j, bil C (u j) (Pi.single j 1) = (m : ℤ) • w := by
  choose f hf using fun k : Fin d => (Submodule.mem_span_range_iff_exists_fun ℚ).1
    (h ▸ Submodule.mem_top : (Pi.single k 1 : Fin d → ℚ) ∈ _)
  obtain ⟨m, hm, g, hg⟩ := clear_den fun x : Fin d × Fin a × Fin b => f x.1 x.2
  have key : ∀ k l, ∑ i, ∑ j, g (k, i, j) * C i j l = if l = k then (m : ℤ) else 0 := by
    intro k l
    have := congrFun (hf k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at this
    apply Int.cast_injective (α := ℚ)
    have e : ((if l = k then (m : ℤ) else 0 : ℤ) : ℚ) = m * (Pi.single k 1 : Fin d → ℚ) l := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [e, ← this]
    push_cast
    simp only [hg, mul_sum, mul_assoc]
  refine ⟨m, hm, fun w => ⟨fun j i => ∑ k, w k * g (k, i, j), funext fun l => ?_⟩⟩
  have e1 : ∀ j, bil C (fun i => ∑ k, w k * g (k, i, j)) (Pi.single j 1) l =
      ∑ i, ∑ k, w k * (g (k, i, j) * C i j l) := fun j => by
    simp [bil, Pi.single_apply, sum_mul, mul_assoc]
  simp only [Finset.sum_apply, e1, Pi.smul_apply, smul_eq_mul]
  calc _ = ∑ k, w k * ∑ i, ∑ j, g (k, i, j) * C i j l := by
        simp only [mul_sum]
        rw [sum_congr rfl fun j _ => sum_comm (s := univ (α := Fin a)), sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
    _ = _ := by simp only [key]; simp [mul_comm]

/-- Integral structure constants of the brackets `layer i × layer 0 → layer i + 1`. -/
abbrev ZBr (D : ℕ → ℕ) : Type := ∀ i, Fin (D i) → Fin (D 0) → Fin (D (i + 1)) → ℤ

/-- Fixed constants `s, t` for which the reductions of `C` modulo every `Q` satisfy
`NilTower.span`. -/
theorem ZBr.exists_span {r : ℕ} {D : ℕ → ℕ} (C : ZBr D)
    (h : ∀ i, i + 1 < r → Submodule.span ℚ (Set.range fun ij : Fin (D i) × Fin (D 0) =>
      (fun k => (C i ij.1 ij.2 k : ℚ) : Fin (D (i + 1)) → ℚ)) = ⊤) :
    ∃ s : ℕ, 0 < s ∧ ∀ Q i, i + 1 < r → ∀ w : Lay Q (D (i + 1)),
      ∃ (u : Fin (D 0) → Lay Q (D i)) (v : Fin (D 0) → Lay Q (D 0)),
        ∑ j, bil (C i) (u j) (v j) = s • w := by
  choose m hm hC using fun i hi => exists_comb (C i) (h i hi)
  let M : ℕ → ℕ := fun i => if hi : i + 1 < r then m i hi else 1
  have hM : ∀ i, 0 < M i := fun i => by unfold M; split_ifs; exacts [hm _ _, one_pos]
  refine ⟨∏ i ∈ range r, M i, prod_pos fun i _ => hM i, fun Q i hi w => ?_⟩
  obtain ⟨z, hz⟩ := dvd_prod_of_mem M (mem_range.2 (show i < r by omega))
  obtain ⟨u, hu⟩ := hC i hi fun k => z * (w k).cast
  refine ⟨fun j l => u j l, fun j l => ((Pi.single j 1 : Fin (D 0) → ℤ) l : ℤ), funext fun k => ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod Q) (congrFun hu k)
  simp only [Finset.sum_apply, Int.cast_sum, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, ZMod.intCast_zmod_cast] at this
  simp only [Finset.sum_apply, bil_cast, this, hz, Pi.smul_apply, nsmul_eq_mul]
  simp only [M, dif_pos hi]
  push_cast; ring

/-- A `NilTower` modulo `Q` whose brackets are the reductions of `C`. -/
def NilTower.ofZ {Γ : Type} [Group Γ] {K : Subgroup Γ} {Q r s : ℕ} {D : ℕ → ℕ} (C : ZBr D)
    (U : ℕ → Subgroup Γ) (anti : ∀ i < r, U (i + 1) ≤ U i) (le : K ≤ U r)
    (φ : ∀ i, Γ → Lay Q (D i))
    (add : ∀ i < r, ∀ g ∈ U i, ∀ h ∈ U i, φ i (g * h) = φ i g + φ i h)
    (zero : ∀ i < r, ∀ g ∈ U (i + 1), φ i g = 0)
    (comm_mem : ∀ i, i + 1 < r → ∀ g ∈ U i, ∀ h ∈ U 0, ⁅g, h⁆ ∈ U (i + 1))
    (comm_eq : ∀ i, i + 1 < r → ∀ g ∈ U i, ∀ h ∈ U 0, φ (i + 1) ⁅g, h⁆ = bil (C i) (φ i g) (φ 0 h))
    (span : ∀ i, i + 1 < r → ∀ w : Lay Q (D (i + 1)),
      ∃ (u : Fin (D 0) → Lay Q (D i)) (v : Fin (D 0) → Lay Q (D 0)),
        ∑ j, bil (C i) (u j) (v j) = s • w) : NilTower K Q r D s (D 0) :=
  ⟨U, anti, le, φ, add, zero, fun i => bil (C i), comm_mem, comm_eq,
    fun i _ => bil_smul (C i), span⟩

/-! ### Thickening -/

/-- `q` with every positive exponent increased by `κ`. -/
noncomputable def thick (κ q : ℕ) : ℕ := ppow q (· + κ)

theorem dvd_thick (κ : ℕ) {q : ℕ} (hq : q ≠ 0) : q ∣ thick κ q := by
  have := ppow_dvd (q := q) (f := id) (g := (· + κ)) fun p _ => Nat.le_add_right _ _
  rwa [ppow_id hq] at this

theorem thick_dvd (κ : ℕ) {q : ℕ} (hq : q ≠ 0) : thick κ q ∣ q ^ (κ + 1) := by
  have := ppow_dvd (q := q) (f := (· + κ)) (g := fun m => id m * (κ + 1)) fun p hp => by
    have := fact_pos hp; simp only [id]; nlinarith
  rwa [← ppow_pow q id, ppow_id hq] at this

theorem thick_mem {q₀ q : ℕ} (κ : ℕ) (hq : q ∈ moduli q₀) : thick κ q ∈ moduli q₀ :=
  mem_moduli_of_dvd ⟨pow_pos hq.1 _, hq.2.pow_left _⟩ (thick_dvd κ hq.1.ne')

theorem fact_thick (κ q p : ℕ) :
    (thick κ q).factorization p = if q.factorization p = 0 then 0 else q.factorization p + κ := by
  rw [thick, fact_ppow]
  by_cases h : q.factorization p = 0 <;> simp [h, ← Nat.support_factorization]

/-- The product of the prime powers of `q` at the primes satisfying `P`. -/
def sel (q : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ∏ p ∈ q.primeFactors.filter P, p ^ q.factorization p

theorem sel_mul (q : ℕ) (P : ℕ → Prop) [DecidablePred P] (hq : q ≠ 0) :
    sel q P * sel q (¬ P ·) = q := (prod_filter_mul_prod_filter_not _ _ _).trans (ppow_id hq)

theorem sel_pos (q : ℕ) (P : ℕ → Prop) [DecidablePred P] : 0 < sel q P :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _

theorem sel_spec {q p : ℕ} {P : ℕ → Prop} [DecidablePred P] (h : (sel q P).factorization p ≠ 0) :
    P p := by
  have hp : p ∈ (sel q P).primeFactors := Finsupp.mem_support_iff.2 h
  have hpr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨l, hl, hd⟩ := (hpr.prime.dvd_finsetProd_iff _).1 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨h1, h2⟩ := mem_filter.1 hl
  rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors h1)).1
    (hpr.dvd_of_dvd_pow hd)]

theorem coprime_sel (q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (sel q P).Coprime (sel q (¬ P ·)) :=
  Nat.coprime_of_dvd fun p hp h1 h2 => sel_spec (P := (¬ P ·))
    (hp.factorization_pos_of_dvd (sel_pos _ _).ne' h2).ne'
    (sel_spec (hp.factorization_pos_of_dvd (sel_pos _ _).ne' h1).ne')

/-- An exact divisor of `thick κ q` is `thick κ r` for an exact divisor `r` of `q`. -/
theorem exists_thick_eq (κ : ℕ) {q q' : ℕ} (hq : q ≠ 0) (h : ExactDvd q' (thick κ q)) :
    ∃ r r', q = r * r' ∧ r.Coprime r' ∧ q' = thick κ r ∧ thick κ q = q' * thick κ r' := by
  obtain ⟨⟨t, ht⟩, hc⟩ := h
  have h0 : q' * t ≠ 0 := ht ▸ ppow_ne_zero _ _
  have hq' : q' ≠ 0 := left_ne_zero_of_mul h0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul h0
  rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq')] at hc
  have e := (sel_mul q (· ∣ q') hq).symm
  have hcop := coprime_sel q (· ∣ q')
  have hr := (sel_pos q (· ∣ q')).ne'
  have hr' := (sel_pos q (¬ · ∣ q')).ne'
  have key : ∀ p, q'.factorization p = (thick κ (sel q (· ∣ q'))).factorization p ∧
      t.factorization p = (thick κ (sel q (¬ · ∣ q'))).factorization p := fun p => by
    have a1 : (thick κ q).factorization p = q'.factorization p + t.factorization p := by
      rw [ht, Nat.factorization_mul hq' ht0]; rfl
    have a2 : q.factorization p = (sel q (· ∣ q')).factorization p +
        (sel q (¬ · ∣ q')).factorization p := by
      conv_lhs => rw [e]
      rw [Nat.factorization_mul hr hr']; rfl
    have a3 : q'.factorization p = 0 ∨ t.factorization p = 0 := by
      by_contra hn
      push Not at hn
      exact disjoint_left.1 hc.disjoint_primeFactors (Finsupp.mem_support_iff.2 hn.1)
        (Finsupp.mem_support_iff.2 hn.2)
    have a4 : (sel q (· ∣ q')).factorization p = 0 ∨ q'.factorization p ≠ 0 :=
      or_iff_not_imp_left.2 fun h =>
        ((Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 h)).factorization_pos_of_dvd
          hq' (sel_spec (P := (· ∣ q')) h)).ne'
    have a5 : (sel q (¬ · ∣ q')).factorization p = 0 ∨ q'.factorization p = 0 :=
      or_iff_not_imp_left.2 fun h => Nat.factorization_eq_zero_of_not_dvd (sel_spec h)
    simp only [fact_thick] at a1 ⊢
    generalize (sel q (· ∣ q')).factorization p = x at *
    generalize (sel q (¬ · ∣ q')).factorization p = y at *
    split_ifs at * <;> omega
  exact ⟨_, _, e, hcop, Nat.eq_of_factorization_eq hq' (ppow_ne_zero _ _) fun p => (key p).1,
    ht.trans (congrArg _ (Nat.eq_of_factorization_eq ht0 (ppow_ne_zero _ _) fun p => (key p).2))⟩

/-! ### Building `RetData` -/

variable {Γ : Type} [Group Γ]

/-- What is needed at an exact divisor `r` of `q` when `Y` covers `K e` modulo
`K (thick κ r)`. -/
structure RetPart (K J : ℕ → Subgroup Γ) (κ L : ℕ) (D : ℕ → ℕ) (s t c₁ c₃ W r e : ℕ)
    (Y : Set Γ) where
  J₀ : Subgroup Γ
  le_J₀ : J r ≤ J₀
  H : Subgroup Γ
  le_H' : K (thick κ r) ≤ H
  Q : ℕ
  Q_pos : 0 < Q
  T : NilTower J₀ Q L D s t
  le_H : T.U 0 ≤ H
  X : Set Γ
  X_sub : X ⊆ ball Y W
  X_mem : X ⊆ T.U 0
  e₁ : ℕ
  e₁_pos : 0 < e₁
  fills : ∀ w : Lay Q (D 0), ∃ x ∈ X, T.φ 0 x = e₁ • w
  size : (J r).index ≤ c₁ * (H.index * Q ^ totRank L D)
  scale : e₁ ≤ c₃ * e

/-- `RetData` from data at the covered exact divisor `r` of each `q`. -/
noncomputable def retData_of {q₀ N N' : ℕ} {K J : ℕ → Subgroup Γ}
    (hK : KFam (moduli q₀) K N) (hJ : KFam (moduli q₀) J N') (κ L : ℕ) (D : ℕ → ℕ)
    {s t c₁ c₃ W : ℕ} (hs : 0 < s)
    (P : ∀ q ∈ moduli q₀, ∀ r, r ∣ q → ∀ e, e ∣ thick κ r → ∀ Y : Set Γ,
      CoversIn (K e) (K (thick κ r)) Y → Nonempty (RetPart K J κ L D s t c₁ c₃ W r e Y)) :
    RetData (moduli q₀) K J where
  θ := thick κ
  A := 1
  B := κ + 1
  θ_mem _ hq := thick_mem κ hq
  le_θ _ hq := Nat.le_of_dvd (ppow_pos _ _) (dvd_thick κ hq.1.ne')
  θ_le _ hq := by rw [one_mul]; exact Nat.le_of_dvd (pow_pos hq.1 _) (thick_dvd κ hq.1.ne')
  r := L
  D := D
  s := s
  s_pos := hs
  t := t
  c := cntC c₁ 1 c₃ (propExp L D)
  k := cntK N' N 1 (propExp L D)
  W := W + 1
  inst q hq q' e hex he Y hY := by
    obtain ⟨r, r', rfl, hc, rfl, hθ⟩ := exists_thick_eq κ hq.1.ne' hex
    obtain ⟨I⟩ := P _ hq r (dvd_mul_right _ _) e he Y hY
    have hr := mem_moduli_of_dvd hq (dvd_mul_right r r')
    have hr' := mem_moduli_of_dvd hq (dvd_mul_left r' r)
    have htr := thick_mem κ hr
    have hte := mem_moduli_of_dvd htr he
    have hl : loss (thick κ (r * r')) (thick κ r) e = e * thick κ r' := by
      rw [loss, hθ, Nat.mul_div_cancel_left _ htr.1]
    have he0 : 0 < e := hte.1
    have ht0 : 0 < thick κ r' := ppow_pos _ _
    have := hK.fin _ hte
    have := hK.fin _ htr
    have : I.H.FiniteIndex := Subgroup.finiteIndex_of_le I.le_H'
    refine ⟨⟨I.J₀, (hJ.anti _ hq _ (dvd_mul_right _ _)).trans I.le_J₀, I.H, I.Q, I.Q_pos, I.T,
      I.le_H, I.X, I.X_sub.trans (ball_le W.le_succ), I.X_mem, I.e₁, I.e₁_pos, I.fills, count_of hex.1 ?_ ?_ ?_⟩⟩
    · rw [hl]
      have h1 : (J (r * r')).index ≤ (J r).index * (J r').index := by
        have := hJ.fin _ hr; have := hJ.fin _ hr'
        exact_mod_cast hJ.index_mul_le hq hc
      have h2 : (J r').index ≤ (e * thick κ r') ^ N' := (hJ.size _ hr').trans
        (Nat.pow_le_pow_left ((Nat.le_of_dvd ht0 (dvd_thick κ hr'.1.ne')).trans
          (Nat.le_mul_of_pos_left _ he0)) _)
      calc _ ≤ c₁ * (I.H.index * I.Q ^ totRank L D) * (e * thick κ r') ^ N' :=
            h1.trans (Nat.mul_le_mul I.size h2)
        _ = _ := by ring
    · rw [hl]
      refine (index_le_of_covers I.le_H' hY fun y hy => mem_ball hy (Nat.le_add_left 1 W)).trans ?_
      rw [Nat.cast_one, one_mul]
      refine mul_le_mul_of_nonneg_right ((hK.index_le hte).trans ?_) kcard_nonneg
      gcongr
      exact Nat.le_mul_of_pos_right _ ht0
    · rw [hl, pow_one]
      exact I.scale.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht0))

end ProductTheory.Ret
