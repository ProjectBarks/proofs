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

public import ThinPart.GapTheory.LiftBlk

@[expose] public section

set_option linter.all false

/-!
# Congruences for block diagonal matrices in the standard basis

`Dv v k x` says that `x` is divisible by `v ^ k`. A block diagonal matrix of determinant one
on each block acting trivially by conjugation modulo `v` is a root of unity on each block
modulo `v`. If moreover it is congruent to `1` modulo a controlled power of `v`, triviality
of the conjugation action modulo `v ^ (j + c)` implies congruence to `1` modulo `v ^ j`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lift

open NumberField IsDedekindDomain Finset Matrix WithZero
open GapTheory.Sel (index_le_of_label)

noncomputable section

variable {E : Type} [Field E] [NumberField E]

/-! ### Depths -/

/-- `x` is divisible by `v ^ k`. -/
def Dv (v : Pl E) (k : ℤ) (x : E) : Prop := val v x ≤ exp (-k)

/-- Every entry of `X` is divisible by `v ^ k`. -/
def Dm (v : Pl E) (k : ℤ) {n : ℕ} (X : Mt n E) : Prop := ∀ p q, Dv v k (X p q)

/-- The additive valuation. -/
def ordv (v : Pl E) (x : E) : ℤ := -log (val v x)

section Dv

variable {v : Pl E} {k l : ℤ} {x y : E}

theorem dv_zero_iff : Dv v 0 x ↔ val v x ≤ 1 := by simp [Dv]

theorem dv_one_iff : Dv v 1 x ↔ val v x < 1 := by
  rw [Dv]
  rcases eq_or_ne (val v x) 0 with h | h
  · simp [h]
  · rw [← exp_log h, exp_le_exp, exp_lt_one_iff]; omega

theorem val_eq_exp (hx : x ≠ 0) : val v x = exp (-ordv v x) := by
  rw [ordv, neg_neg, exp_log ((Valuation.ne_zero_iff _).2 hx)]

theorem Dv.zero : Dv v k 0 := by simp [Dv]

theorem Dv.mono (h : Dv v k x) (hl : l ≤ k) : Dv v l x := h.trans (exp_le_exp.2 (by omega))

theorem Dv.add (hx : Dv v k x) (hy : Dv v k y) : Dv v k (x + y) := (val v).map_add_le hx hy

theorem Dv.sub (hx : Dv v k x) (hy : Dv v k y) : Dv v k (x - y) := (val v).map_sub_le hx hy

theorem Dv.mul (hx : Dv v k x) (hy : Dv v l y) : Dv v (k + l) (x * y) := by
  rw [Dv, map_mul, neg_add, exp_add]; exact mul_le_mul' hx hy

theorem Dv.sum {ι : Type*} {s : Finset ι} {f : ι → E} (h : ∀ i ∈ s, Dv v k (f i)) :
    Dv v k (∑ i ∈ s, f i) := (val v).map_sum_le h

theorem Dv.le_one (h : Dv v k x) (hk : 0 ≤ k) : val v x ≤ 1 := dv_zero_iff.1 (h.mono hk)

theorem Dv.of_mul (hy : y ≠ 0) (h : Dv v (k + ordv v y) (x * y)) : Dv v k x := by
  rw [Dv, map_mul, val_eq_exp hy, neg_add, exp_add] at h
  exact le_of_mul_le_mul_right h exp_pos

variable {n : ℕ} {X Y : Mt n E}

theorem Dm.mul (hX : Dm v k X) (hY : Dm v l Y) : Dm v (k + l) (X * Y) := fun p q =>
  show Dv v (k + l) (∑ r, X p r * Y r q) from Dv.sum fun r _ => (hX p r).mul (hY r q)

theorem Dm.mono (hX : Dm v k X) (hl : l ≤ k) : Dm v l X := fun p q => (hX p q).mono hl

theorem Dm.im (hX : Dm v 0 X) : IM v X := fun p q => dv_zero_iff.1 (hX p q)

theorem IM.dm (hX : IM v X) : Dm v 0 X := fun p q => dv_zero_iff.2 (hX p q)

/-- The ideal `v ^ k` of the valuation ring. -/
def idl (v : Pl E) (k : ℤ) : Ideal (Ov v) where
  carrier := {x | Dv v k (x : E)}
  add_mem' := Dv.add
  zero_mem' := Dv.zero
  smul_mem' c x h := by
    have := (dv_zero_iff.2 (show val v c ≤ 1 from c.2)).mul h
    rwa [zero_add] at this

/-- Determinants of congruent matrices are congruent. -/
theorem dv_det_sub (hX : IM v X) (hY : IM v Y) (h : Dm v k (X - Y)) : Dv v k (X.det - Y.det) := by
  have e : hX.lift.map (Ideal.Quotient.mk (idl v k)) = hY.lift.map (Ideal.Quotient.mk (idl v k)) :=
    Matrix.ext fun p q => Ideal.Quotient.eq.2 (h p q)
  have := congrArg det e
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.map_det, Ideal.Quotient.eq] at this
  rw [← hX.coe_det, ← hY.coe_det]; exact this

/-! ### One block -/

/-- The entries of the commutator with a matrix unit. -/
theorem comm_single (X : Mt n E) (b c p q : Fin n) :
    (X * Matrix.single b c (1 : E) - Matrix.single b c (1 : E) * X : Mt n E) p q =
      (if q = c then X p b else 0) - if p = b then X c q else 0 := by
  rw [Matrix.sub_apply]
  congr 1
  · split_ifs with h
    · subst h; simp
    · exact mul_single_apply_of_ne _ _ _ _ _ h _
  · split_ifs with h
    · subst h; simp
    · exact single_mul_apply_of_ne _ _ _ _ _ h _

/-- A matrix commuting with the matrix units modulo `v ^ k` is scalar modulo `v ^ k`. -/
theorem dm_sub_smul {b0 : Fin n}
    (h : ∀ b c, Dm v k (X * Matrix.single b c (1 : E) - Matrix.single b c (1 : E) * X)) :
    Dm v k (X - X b0 b0 • (1 : Mt n E)) := fun p q => by
  have := h q b0 p b0
  rw [comm_single, if_pos rfl] at this
  rw [Matrix.sub_apply, Matrix.smul_apply]
  by_cases hpq : p = q
  · subst hpq; simpa using this
  · simpa [hpq, one_apply_ne hpq] using this

theorem dv_pow_sub_one (hX : IM v X) (hd : X.det = 1) {c : E} (hc : val v c ≤ 1)
    (h : Dm v k (X - c • (1 : Mt n E))) : Dv v k (c ^ n - 1) := by
  have := dv_det_sub (IM.smul hc IM.one) hX fun p q => by
    have := Dv.sub Dv.zero (h p q)
    rwa [zero_sub, Matrix.sub_apply, neg_sub] at this
  rwa [det_smul, det_one, mul_one, Fintype.card_fin, hd] at this

/-- Roots of unity close to `1`. -/
theorem dv_of_pow {c : E} {m s j : ℕ} {t : ℤ} (hm : m ≠ 0) (ht : ordv v (m : E) ≤ t)
    (hs : t < s) (hc : Dv v s (c - 1)) (h : Dv v (j + t) (c ^ m - 1)) : Dv v j (c - 1) := by
  have hm0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hp : ∀ i : ℕ, Dv v s (c ^ i - 1) := fun i => by
    induction i with
    | zero => simpa using Dv.zero
    | succ i ih =>
      have h1 : Dv v 0 (c ^ i) := by
        simpa using (ih.mono (Int.natCast_nonneg s)).add (dv_zero_iff.2 (by simp) : Dv v 0 1)
      have := ((h1.mul hc).mono (by omega)).add ih
      convert this using 1; ring
  set S : E := ∑ i ∈ range m, c ^ i
  have hS : Dv v s (S - m) := by
    have : S - m = ∑ i ∈ range m, (c ^ i - 1) := by simp [S, sum_sub_distrib]
    rw [this]; exact Dv.sum fun i _ => hp i
  have hvS : val v S = val v m := by
    have hlt : val v (S - m) < val v m := by
      rw [val_eq_exp hm0]; exact hS.trans_lt (exp_lt_exp.2 (by omega))
    have := (val v).map_add_eq_of_lt_right hlt
    rwa [sub_add_cancel] at this
  rw [← mul_geom_sum] at h
  change val v ((c - 1) * S) ≤ _ at h
  rw [map_mul, hvS, val_eq_exp hm0] at h
  refine le_of_mul_le_mul_right (h.trans ?_) (exp_pos (a := -ordv v (m : E)))
  rw [← exp_add, exp_le_exp]; omega

/-- From trivial conjugation to commuting. -/
theorem dm_comm {X Y A : Mt n E} (hX : Dm v 0 X) (hXY : Y * X = 1)
    (h : Dm v k (X * A * Y - A)) : Dm v k (X * A - A * X) := by
  have := h.mul hX
  rwa [add_zero, sub_mul, mul_assoc, hXY, mul_one] at this

theorem ordv_nonneg {m : ℕ} (hm : m ≠ 0) : 0 ≤ ordv v (m : E) := by
  have : Dv v 0 (m : E) := dv_zero_iff.2 (by exact_mod_cast v.valuation_le_one (K := E) m)
  rw [Dv, val_eq_exp (Nat.cast_ne_zero.2 hm), exp_le_exp] at this; omega

theorem dv_ordv (hx : x ≠ 0) : Dv v (ordv v x) x := (val_eq_exp hx).le

theorem ordv_of_notMem {d : 𝓞 E} (hd : d ∉ v.asIdeal) : ordv v (d : E) = 0 := by
  rw [ordv, val_eq_one hd]; simp

/-- **Depth from conjugation on one block.** -/
theorem dm_sub_one_of_comm {s j : ℕ} {t : ℤ} (hn : 0 < n) (hd : X.det = 1)
    (ht : ordv v (n : E) ≤ t) (hs : t < s) (hX : Dm v s (X - 1))
    (h : ∀ b c, Dm v (j + t) (X * Matrix.single b c (1 : E) - Matrix.single b c (1 : E) * X)) :
    Dm v j (X - 1) := by
  let b0 : Fin n := ⟨0, hn⟩
  have ht0 : 0 ≤ t := (ordv_nonneg hn.ne').trans ht
  have hI : IM v X := IM.of_close IM.one fun p q => dv_one_iff.1 ((hX p q).mono (by omega))
  have h1 := dm_sub_smul (b0 := b0) h
  have h2 : Dv v s (X b0 b0 - 1) := by simpa using hX b0 b0
  have h3 := dv_of_pow hn.ne' ht hs h2 (dv_pow_sub_one hI hd (hI b0 b0) h1)
  intro p q
  have h4 : Dv v j ((X b0 b0 - 1) * (1 : Mt n E) p q) := by
    simpa using h3.mul (IM.one.dm p q)
  convert ((h1 p q).mono (show (j : ℤ) ≤ j + t by omega)).add h4 using 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- The loss for blocks of size at most `N`: the valuation of `N !` at `v`. -/
def loss (v : Pl E) (N : ℕ) : ℕ := (ordv v (N.factorial : E)).toNat

theorem ordv_le_loss {m N : ℕ} (hm : 0 < m) (hN : m ≤ N) : ordv v (m : E) ≤ loss v N := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hm hN
  have hr0 : r ≠ 0 := fun e => N.factorial_ne_zero (by rw [hr, e, mul_zero])
  have h1 := ordv_nonneg (v := v) hr0
  have h2 : ordv v (N.factorial : E) = ordv v (m : E) + ordv v (r : E) := by
    rw [ordv, hr, Nat.cast_mul, map_mul, val_eq_exp (v := v) (Nat.cast_ne_zero.2 hm.ne'),
      val_eq_exp (v := v) (Nat.cast_ne_zero.2 hr0), ← exp_add, log_exp]; ring
  rw [loss]; omega

/-- The loss is controlled by `N !`. -/
theorem dv_loss (N : ℕ) : Dv v (loss v N) (N.factorial : E) := by
  rw [loss, Int.toNat_of_nonneg (ordv_nonneg N.factorial_ne_zero)]
  exact dv_ordv (Nat.cast_ne_zero.2 N.factorial_ne_zero)

theorem loss_eq_zero {N : ℕ} (h : (N.factorial : 𝓞 E) ∉ v.asIdeal) : loss v N = 0 := by
  have := ordv_of_notMem h
  rw [loss, show ((N.factorial : E)) = ((N.factorial : 𝓞 E) : E) by simp, this]; rfl

end Dv

/-! ### Block diagonal matrices -/

section Blk

variable {β : Type} [DecidableEq β] {n : ℕ} {blk : Fin n → β} {v : Pl E} {u : (Mt n E)ˣ} {k : ℤ}

theorem Dm.bk {X : Mt n E} (h : Dm v k X) (i : β) : Dm v k (Lift.bk blk i X) := fun _ _ => h _ _

theorem BD.dm {X : Mt n E} (hX : BD blk X) (h : ∀ i, Dm v k (bk blk i X)) : Dm v k X :=
  hX.forall (P := Dv v k) Dv.zero h

/-- Block structure and block determinants descend along `up`. -/
theorem bd_det_of_up {F : Type} [Field F] [Algebra E F] {X : Mt n E} {Z : Mt n F}
    (hX : up X = Z) (hZ : BD blk Z) (hd : ∀ i, (bk blk i Z).det = 1) :
    BD blk X ∧ ∀ i, (bk blk i X).det = 1 := by
  subst hX
  refine ⟨fun p q h => (map_eq_zero (algebraMap E F)).1 (hZ p q h), fun i => (algebraMap E F).injective ?_⟩
  rw [RingHom.map_det, map_one]; exact hd i

/-- `u` acts trivially by conjugation modulo `v ^ k` on the matrices `b • A` for integral
block diagonal `A`. -/
def CgCj (blk : Fin n → β) (v : Pl E) (b : E) (k : ℤ) (u : (Mt n E)ˣ) : Prop :=
  ∀ A : Mt n E, BD blk A → Dm v 0 A → Dm v k (b • (cj u A - A))

theorem cj_sub_apply (u : (Mt n E)ˣ) (A : Mt n E) (l m : Fin n) : (cj u A - A : Mt n E) l m =
    ∑ p, ∑ q, A p q * (cj u (Matrix.single p q (1 : E)) - Matrix.single p q 1 : Mt n E) l m := by
  have e : ∀ p q, A p q • (cj u (Matrix.single p q (1 : E)) - Matrix.single p q 1) =
      cj u (Matrix.single p q (A p q)) - Matrix.single p q (A p q) := fun p q => by
    rw [smul_sub, ← cj_smul, smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [cj, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib, Matrix.sum_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  exact (congrFun (congrFun (e p q) l) m).symm

/-- It suffices to test matrix units. -/
theorem cgCj_iff {b : E} : CgCj blk v b k u ↔ ∀ p q, blk p = blk q →
    Dm v k (b • (cj u (Matrix.single p q (1 : E)) - Matrix.single p q 1)) := by
  refine ⟨fun h p q hpq => h _ (BD.single hpq 1) (IM.eu p q).dm, fun h A hA hI l m => ?_⟩
  rw [Matrix.smul_apply, cj_sub_apply, smul_eq_mul, mul_sum]
  refine Dv.sum fun p _ => ?_
  rw [mul_sum]
  refine Dv.sum fun q _ => ?_
  by_cases hpq : blk p = blk q
  · rw [mul_left_comm]; simpa using (hI p q).mul (h p q hpq l m)
  · rw [hA p q hpq, zero_mul, mul_zero]; exact Dv.zero

/-- Triviality modulo `v ^ k` on a set of integral generators passes to the algebra they
generate. -/
theorem dm_cj_sub_of_adjoin {s : Set (Mt n E)}
    (h : ∀ X ∈ s, Dm v 0 X ∧ Dm v 0 (cj u X) ∧ Dm v k (cj u X - X)) {X : Mt n E}
    (hX : X ∈ Algebra.adjoin (𝓞 E) s) : Dm v 0 X ∧ Dm v 0 (cj u X) ∧ Dm v k (cj u X - X) := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX => exact h X hX
  | algebraMap r =>
    have : Dm v 0 ((r : E) • (1 : Mt n E)) := (IM.smul (v.valuation_le_one r) IM.one).dm
    rw [am_eq, cj_smul, cj_unit, sub_self]; exact ⟨this, this, fun _ _ => Dv.zero⟩
  | add X Y _ _ hX hY =>
    rw [cj_add, add_sub_add_comm]
    exact ⟨fun p q => (hX.1 p q).add (hY.1 p q), fun p q => (hX.2.1 p q).add (hY.2.1 p q),
      fun p q => (hX.2.2 p q).add (hY.2.2 p q)⟩
  | mul X Y _ _ hX hY =>
    rw [cj_prod, show cj u X * cj u Y - X * Y = (cj u X - X) * cj u Y + X * (cj u Y - Y) by
      noncomm_ring]
    exact ⟨hX.1.mul hY.1, hX.2.1.mul hY.2.1, fun p q =>
      ((hX.2.2.mul hY.2.1 p q).mono (by omega)).add ((hX.1.mul hY.2.2 p q).mono (by omega))⟩

/-- `CgCj` from generators of an algebra containing `b` times the matrix units. -/
theorem CgCj.of_adjoin {s : Set (Mt n E)} {b : E}
    (h : ∀ X ∈ s, Dm v 0 X ∧ Dm v 0 (cj u X) ∧ Dm v k (cj u X - X))
    (hs : ∀ p q, blk p = blk q → ∃ d : 𝓞 E, d ∉ v.asIdeal ∧
      (d : E) • b • Matrix.single p q (1 : E) ∈ Algebra.adjoin (𝓞 E) s) : CgCj blk v b k u :=
  cgCj_iff.2 fun p q hpq l m => by
    obtain ⟨d, hd, hX⟩ := hs p q hpq
    have := (dm_cj_sub_of_adjoin h hX).2.2 l m
    rwa [cj_smul, cj_smul, ← smul_sub, ← smul_sub, Dv, Matrix.smul_apply, smul_eq_mul,
      map_mul, val_eq_one hd, one_mul] at this

/-- The commutators on one block. -/
theorem CgCj.comm {b : E} (hb : b ≠ 0) (h : CgCj blk v b k u) (hu : BD blk (u : Mt n E)) (i : β)
    (hX : Dm v 0 (bk blk i u)) (c d : Fin (sz blk i)) :
    Dm v (k - ordv v b) (bk blk i u * Matrix.single c d (1 : E) -
      Matrix.single c d (1 : E) * bk blk i u) := by
  have hcd : blk (ix blk i c) = blk (ix blk i d) := (blk_ix i c).trans (blk_ix i d).symm
  refine dm_comm hX (mul_eq_one_comm.1 (hu.bk_mul_inv i)) fun p q => Dv.of_mul hb ?_
  have := cgCj_iff.1 h _ _ hcd (ix blk i p) (ix blk i q)
  rw [sub_add_cancel, mul_comm, ← bk_single, ← hu.bk_cj (BD.single hcd 1)]
  exact this

/-- **Depth from conjugation, with an extra factor `b`.** If `u ≡ 1` modulo `v ^ s` with
`s > loss v N` and `u` acts trivially by conjugation on the `b • A` modulo
`v ^ (j + loss v N + ordv v b)`, then `u ≡ 1` modulo `v ^ j`. -/
theorem dm_sub_one_of_cgCj' {N s j : ℕ} {b : E} (hb : b ≠ 0) (hN : ∀ i, sz blk i ≤ N)
    (hu : BD blk (u : Mt n E)) (hd : ∀ i, (bk blk i (u : Mt n E)).det = 1)
    (hs : loss v N < s) (hX : Dm v s ((u : Mt n E) - 1))
    (h : CgCj blk v b (j + loss v N + ordv v b) u) : Dm v j ((u : Mt n E) - 1) := by
  refine hu.sub_one.dm fun i => ?_
  rw [bk_sub, bk_one]
  rcases Nat.eq_zero_or_pos (sz blk i) with e | e
  · exact fun p => absurd p.2 (by omega)
  have hX' : Dm v s (bk blk i (u : Mt n E) - 1) := by
    have := hX.bk (blk := blk) i; rwa [bk_sub, bk_one] at this
  have hI : Dm v 0 (bk blk i (u : Mt n E)) := fun p q => by
    simpa using ((hX' p q).mono (Int.natCast_nonneg s)).add (IM.one.dm p q)
  refine dm_sub_one_of_comm e (hd i) (ordv_le_loss e (hN i)) (by exact_mod_cast hs) hX'
    fun c d => ?_
  simpa using h.comm hb hu i hI c d

/-- **Depth from conjugation.** If `u ≡ 1` modulo `v ^ s` with `s > loss v N` and `u` acts
trivially by conjugation modulo `v ^ (j + loss v N)`, then `u ≡ 1` modulo `v ^ j`. -/
theorem dm_sub_one_of_cgCj {N s j : ℕ} (hN : ∀ i, sz blk i ≤ N)
    (hu : BD blk (u : Mt n E)) (hd : ∀ i, (bk blk i (u : Mt n E)).det = 1)
    (hs : loss v N < s) (hX : Dm v s ((u : Mt n E) - 1))
    (h : ∀ A : Mt n E, BD blk A → Dm v 0 A → Dm v (j + loss v N) (cj u A - A)) :
    Dm v j ((u : Mt n E) - 1) :=
  dm_sub_one_of_cgCj' one_ne_zero hN hu hd hs hX fun A hA hI => by
    simpa [ordv] using h A hA hI

/-! ### Scalars modulo `v` -/

/-- `u` is integral at `v` and acts trivially by conjugation modulo `v`. -/
def Triv1 (blk : Fin n → β) (v : Pl E) (u : (Mt n E)ˣ) : Prop :=
  Dm v 0 (u : Mt n E) ∧ ∀ A : Mt n E, BD blk A → Dm v 0 A → Dm v 1 (cj u A - A)

theorem Triv1.comm (hu : BD blk (u : Mt n E)) (h : Triv1 blk v u) (i : β) (c d : Fin (sz blk i)) :
    Dm v 1 (bk blk i u * Matrix.single c d (1 : E) - Matrix.single c d (1 : E) * bk blk i u) := by
  have hc : CgCj blk v 1 1 u := fun A hA hI => by simpa using h.2 A hA hI
  simpa [ordv] using hc.comm one_ne_zero hu i (h.1.bk i) c d

theorem Triv1.exists_zeta (hu : BD blk (u : Mt n E)) {i : β} (hi : 0 < sz blk i)
    (hd : (bk blk i (u : Mt n E)).det = 1) (h : Triv1 blk v u) :
    ∃ ζ : rootsOfUnity (sz blk i) (Kv v),
      (bk blk i (u : Mt n E)).map (rd v) = ((ζ : (Kv v)ˣ) : Kv v) • (1 : Mt _ (Kv v)) := by
  have hX := (h.1.bk (blk := blk) i).im
  exact exists_scalar hi hX hd fun c d => (IM.rd_eq_iff (hX.mul (IM.eu c d))
    ((IM.eu c d).mul hX)).2 fun p q => dv_one_iff.1 (h.comm hu i c d p q)

/-- **Scalars modulo `v`** for block diagonal matrices. -/
theorem exists_scalar_blk (hu : BD blk (u : Mt n E)) (hd : ∀ i, (bk blk i (u : Mt n E)).det = 1)
    (h : Triv1 blk v u) : ∃ c : β → E, (∀ i, Dv v 1 (c i ^ sz blk i - 1)) ∧
      Dm v 1 ((u : Mt n E) - diagonal fun p => c (blk p)) := by
  have key : ∀ i, ∃ c : E, Dv v 1 (c ^ sz blk i - 1) ∧
      Dm v 1 (bk blk i (u : Mt n E) - c • (1 : Mt _ E)) := fun i => by
    rcases Nat.eq_zero_or_pos (sz blk i) with e | e
    · exact ⟨1, by simpa using Dv.zero, fun p => absurd p.2 (by omega)⟩
    let b0 : Fin (sz blk i) := ⟨0, e⟩
    have h1 := dm_sub_smul (b0 := b0) (h.comm hu i)
    have hI := (h.1.bk (blk := blk) i).im
    exact ⟨_, dv_pow_sub_one hI (hd i) (hI b0 b0) h1, h1⟩
  choose c hc hc' using key
  refine ⟨c, hc, BD.dm (blk := blk) (fun p q hpq => ?_) fun i p q => ?_⟩
  · rw [Matrix.sub_apply, hu p q hpq, diagonal_apply_ne _ fun e => hpq (congrArg blk e), sub_zero]
  · have := hc' i p q
    change Dv v 1 ((u : Mt n E) (ix blk i p) (ix blk i q) -
      diagonal (fun p => c (blk p)) (ix blk i p) (ix blk i q))
    by_cases e : p = q
    · subst e; simpa [bk_apply, blk_ix (blk := blk)] using this
    · rw [diagonal_apply_ne _ ((ix_inj i).ne e)]
      simpa [bk_apply, one_apply_ne e] using this

variable [Fintype β] {Y : Type*} [Group Y]

/-- **Counting classes modulo `v`** for block diagonal matrices: if the elements of `K` are
integral at `v` and act trivially by conjugation modulo `v`, and `H` contains those congruent
to `1` modulo `v`, then `[K : H ⊓ K]` is at most the product of the block sizes. -/
theorem relIndex_le_of_triv1 (ρ : Y →* (Mt n E)ˣ) (K H : Subgroup Y)
    (hu : ∀ y ∈ K, BD blk (ρ y : Mt n E)) (hd : ∀ y ∈ K, ∀ i, (bk blk i (ρ y : Mt n E)).det = 1)
    (h : ∀ y ∈ K, Triv1 blk v (ρ y)) (hH : ∀ y ∈ K, Dm v 1 ((ρ y : Mt n E) - 1) → y ∈ H) :
    H.relIndex K ≠ 0 ∧ H.relIndex K ≤ ∏ i : NB blk, sz blk i.1 := by
  let r : Y → ∀ i : NB blk, Mt (sz blk i.1) (Kv v) := fun y i => (bk blk i.1 (ρ y)).map (rd v)
  choose ζ hζ using fun (y : K) (i : NB blk) => (h y y.2).exists_zeta (hu y y.2) i.2 (hd y y.2 i)
  have : ∀ i : NB blk, NeZero (sz blk i.1) := fun i => ⟨i.2.ne'⟩
  have hI : ∀ (y : K) (i : NB blk), IM v (bk blk i.1 (ρ y)) := fun y i => ((h y y.2).1.bk i.1).im
  obtain ⟨h0, h1⟩ := index_le_of_label (H.subgroupOf K) ζ fun y y' e => hH _ (y⁻¹ * y').2 <|
    (hu _ (y⁻¹ * y').2).sub_one.dm fun i => by
      rw [bk_sub, bk_one]
      rcases Nat.eq_zero_or_pos (sz blk i) with e0 | e0
      · exact fun p => absurd p.2 (by omega)
      let i' : NB blk := ⟨i, e0⟩
      have e1 : r y i' = r y' i' := (hζ y i').trans (e ▸ (hζ y' i').symm)
      have e2 : ∀ y y' : K, r (y * y' : K) i' = r y i' * r y' i' := fun y y' => by
        simp only [r]; rw [← (hI y i').rd_mul (hI y' i'), ← (hu y y.2).bk_mul]; simp
      refine fun p q => dv_one_iff.2 ((IM.rd_eq_iff (hI _ i') IM.one).1 ?_ p q)
      change r (y⁻¹ * y' : K) i' = _
      rw [e2, ← e1, ← e2, inv_mul_cancel]; simp [r, bk_one]
  rw [Nat.card_pi] at h1
  exact ⟨h0, h1.trans (prod_le_prod' fun i _ => card_rootsOfUnity _ _)⟩

/-- The number of classes is at most `N ^ R`. -/
theorem prod_sz_le {R N : ℕ} (hR : Fintype.card β ≤ R) (hN : ∀ i, sz blk i ≤ N) :
    ∏ i : NB blk, sz blk i.1 ≤ max N 1 ^ R := by
  refine (prod_le_pow_card univ (fun i : NB blk => sz blk i.1) (max N 1)
    fun i _ => (hN i).trans (le_max_left _ _)).trans ?_
  exact Nat.pow_le_pow_right (by omega) ((Fintype.card_subtype_le _).trans hR)

end Blk

/-! ### Descent count for an action by automorphisms -/

/-- **Counting by cocycles** for an action of a finite group `G` on `Z` by automorphisms. -/
theorem index_le_of_mulAut {G Y Z : Type*} [Group G] [Finite G] [Group Y] [Group Z]
    (φ : Y →* Z) (σ : G →* MulAut Z) {C : Set Z} (hC : C.Finite) {e : ℕ} (he : C.ncard ≤ e)
    (h : ∀ g y, σ g (φ y) * (φ y)⁻¹ ∈ C) (H : Subgroup Y)
    (hH : ∀ y, (∀ g, σ g (φ y) = φ y) → y ∈ H) : H.index ≠ 0 ∧ H.index ≤ e ^ Nat.card G :=
  index_le_of_cocycle φ (fun g => (σ g).toMonoidHom) hC he h H hH

end

end GapTheory.Lift
