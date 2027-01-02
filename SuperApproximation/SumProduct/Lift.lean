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

public import SuperApproximation.SumProduct.Loop
public import SuperApproximation.SumProduct.End

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Real (exp log)
open VF (red rep)

/-! # The homomorphisms attached to a good frame -/

namespace VF
variable {L : Type} [Field L] (V : VF L) {k r : ℕ}

/-- A vector-valued map with integral values, additive modulo `ϖ^b`. -/
structure AVH (G : Type) [AddCommGroup G] (k : ℕ) (b : ℤ) where
  f : G → Fin k → L
  mem : ∀ x, V.DV 0 (f x)
  add : ∀ x y, V.DV b (f (x + y) - (f x + f y))

variable {V} {b : ℤ}

/-- Reduction of vectors. -/
def redV (b : ℤ) (x : Fin k → L) : Fin k → V.Q 0 b := fun l => red 0 b (x l)

theorem redV_eq_iff {x y : Fin k → L} (hx : V.DV 0 x) (hy : V.DV 0 y) :
    (redV b x : Fin k → V.Q 0 b) = redV b y ↔ V.DV b (x - y) :=
  funext_iff.trans (forall_congr' fun l => red_eq_iff (hx l) (hy l))

theorem redV_add {x y : Fin k → L} (hx : V.DV 0 x) (hy : V.DV 0 y) :
    (redV b (x + y) : Fin k → V.Q 0 b) = redV b x + redV b y :=
  funext fun l => red_add (hx l) (hy l)

namespace AVH
variable {G : Type} [AddCommGroup G] (Φ : V.AVH G k b)

theorem zero : V.DV b (Φ.f 0) := fun l => by
  have := Φ.add 0 0 l
  rw [add_zero] at this
  convert V.neg this using 1; simp

theorem sub (x y : G) : V.DV b (Φ.f (x - y) - (Φ.f x - Φ.f y)) := fun l => by
  have := Φ.add (x - y) y l
  rw [sub_add_cancel] at this
  convert V.neg this using 1; simp; ring

theorem nsmul (t : ℕ) (x : G) : V.DV b (Φ.f (t • x) - (t : L) • Φ.f x) := by
  induction t with
  | zero => simpa using Φ.zero
  | succ t ih =>
    intro l
    rw [succ_nsmul]
    convert V.add (Φ.add (t • x) x l) (ih l) using 1
    simp; ring

theorem congr {x y : G} (h : V.DV b (Φ.f (x - y))) : V.DV b (Φ.f x - Φ.f y) :=
  fun l => V.of_sub (V.symm (Φ.sub x y l)) (h l)

/-- Composition with a linear form. -/
def comp {H : Type} [AddCommGroup H] (s : H → G) (hs : ∀ x y, V.DV b (Φ.f (s (x + y) - (s x + s y))))
    (lam : Fin k → L) (a : ℤ) (hl : ∀ (c : ℤ) z, V.DV c z → V.D (a + c) (lam ⬝ᵥ z)) :
    V.AH H a b where
  f x := lam ⬝ᵥ Φ.f (s x)
  mem x := by simpa using hl 0 _ (Φ.mem _)
  add x y := by
    rw [← dotProduct_add, ← dotProduct_sub]
    exact hl b _ fun l => V.trans (Φ.congr (hs x y) l) (Φ.add _ _ l)

end AVH

/-- Correcting a vector-valued almost homomorphism. -/
theorem exists_avh {G : Type} [AddCommGroup G] [Fintype G] (ψ : G → Fin k → L)
    (hψ : ∀ x, V.DV 0 (ψ x)) {m : ℕ} (hm : 12 ≤ m)
    (h : m * cnt (fun t : G × G => ¬ V.DV b (ψ t.1 + ψ t.2 - ψ (t.1 + t.2))) ≤
      Fintype.card (G × G)) :
    ∃ Φ : V.AVH G k b, m * cnt (fun x => ¬ V.DV b (ψ x - Φ.f x)) ≤ 2 * Fintype.card G := by
  have e : cnt (fun t : G × G => (redV b (ψ (t.1 + t.2)) : Fin k → V.Q 0 b) ≠
      redV b (ψ t.1) + redV b (ψ t.2)) =
      cnt (fun t : G × G => ¬ V.DV b (ψ t.1 + ψ t.2 - ψ (t.1 + t.2))) :=
    cnt_congr fun t => by
      rw [← redV_add (hψ _) (hψ _), Ne, eq_comm, redV_eq_iff (V.dv_add (hψ _) (hψ _)) (hψ _)]
  rw [← e, Fintype.card_prod, Nat.cast_mul] at h
  have hc := cnt_nonneg (fun t : G × G => (redV b (ψ (t.1 + t.2)) : Fin k → V.Q 0 b) ≠
      redV b (ψ t.1) + redV b (ψ t.2))
  have hm' : (12 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf⟩ := exists_addHom (fun x => (redV b (ψ x) : Fin k → V.Q 0 b)) (by nlinarith)
  have hrep : ∀ x, V.DV 0 fun l => rep (f x l) := fun x l => rep_mem _
  have hred : ∀ x, (redV b fun l => rep (f x l)) = f x := fun x => funext fun l => red_rep _
  refine ⟨⟨fun x l => rep (f x l), hrep, fun x y => ?_⟩, ?_⟩
  · rw [← redV_eq_iff (hrep _) (V.dv_add (hrep x) (hrep y)), redV_add (hrep x) (hrep y), hred,
      hred, hred, map_add]
  · have e2 : cnt (fun x => ¬ V.DV b (ψ x - fun l => rep (f x l))) =
        cnt fun x => f x ≠ redV b (ψ x) :=
      cnt_congr fun x => by rw [Ne, eq_comm, ← hred x, redV_eq_iff (hψ x) (hrep x), hred]
    change m * cnt (fun x => ¬ V.DV b (ψ x - fun l => rep (f x l))) ≤ _
    rw [e2]
    have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    refine le_of_mul_le_mul_left ?_ hG
    nlinarith [mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ m by positivity)]

namespace Frame
variable {Y : Fin r → Fin k → L} (F : V.Frame Y)

theorem T_eq (i j : Fin r) : F.T i j = F.f j ⬝ᵥ Y i := by
  have e : Y i = cmb F.T F.W i := congrFun F.hY i
  rw [e, cmb, dotProduct_sum]
  simp [F.dual]

theorem d_adj (hY : ∀ i, V.DV 0 (Y i)) (i j : Fin r) : V.D 0 (F.T.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  have := V.d_det (F.T.updateRow j (Pi.single i 1)) 0 fun i' j' => by
    by_cases e : i' = j
    · subst e; rw [Matrix.updateRow_self]; exact V.dv_single i V.one j'
    · rw [Matrix.updateRow_ne e, F.T_eq]
      exact dot0 (F.hf _) (hY _)
  simpa using this

/-- A form killing `Y` modulo `ϖ^N` kills `W` modulo `ϖ^(N-g)`. -/
theorem d_W {N : ℤ} {ξ : Fin k → L} (hY0 : ∀ i, V.DV 0 (Y i))
    (hY : ∀ i, V.D N (ξ ⬝ᵥ Y i)) (j : Fin r) : V.D (N - F.g) (ξ ⬝ᵥ F.W j) := by
  let v : Fin r → L := fun j => ξ ⬝ᵥ F.W j
  have h1 : ∀ i, V.D N (F.T.mulVec v i) := fun i => by
    have e : Y i = cmb F.T F.W i := congrFun F.hY i
    have := hY i
    rw [e, cmb, dotProduct_sum] at this
    simp only [dotProduct_smul, smul_eq_mul] at this
    exact this
  have h2 : V.D N (F.T.det * v j) := by
    have : F.T.det * v j = F.T.adjugate.mulVec (F.T.mulVec v) j := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
    rw [this]
    exact V.dot (i := 0) (F.d_adj hY0 j) h1 (by simp)
  rw [← V.ex_mul_iff F.hg, add_sub_cancel]; exact h2

theorem d_res_sub {N : ℤ} {ξ : Fin k → L} (hY0 : ∀ i, V.DV 0 (Y i))
    (hY : ∀ i, V.D N (ξ ⬝ᵥ Y i)) {x : Fin k → L} (hx : V.DV 0 x) :
    V.D (N - F.g) (ξ ⬝ᵥ F.res x - ξ ⬝ᵥ x) := by
  rw [res, dotProduct_sub, sub_sub_cancel_left, dotProduct_sum]
  exact V.neg (V.sum fun i _ => by
    rw [dotProduct_smul]; exact V.mul' (dot0 (F.hf i) hx) (F.d_W hY0 hY i) (by simp))

end Frame
end VF


theorem exists_not_two {X : Type*} [Fintype X] [Nonempty X] (Q Q' : X → Prop)
    (h : cnt Q + cnt Q' < Fintype.card X) : ∃ x, ¬ Q x ∧ ¬ Q' x := by
  by_contra hc
  have h1 := cnt_le_add (Q := fun _ => True) (Q' := Q) (Q'' := Q') fun x _ => by
    by_contra h; exact hc ⟨x, not_or.1 h⟩
  have h2 : cnt (fun _ : X => True) = Fintype.card X := by simp [cnt, ind]
  linarith

namespace Pl
variable (P : Pl)

/-- Elements of `O / p^A` vanishing modulo `p^a` are multiples of `p^a`. -/
theorem exists_nsmul {A a : ℕ} {x : P.L} (hx : P.V.D (P.e * a) x) :
    ∃ c : P.V.Q 0 (P.e * A : ℕ), (P.p ^ a) • c = red 0 _ x := by
  have h := P.ex_ppow a
  have hy : P.V.D 0 (((P.p ^ a : ℕ) : P.L)⁻¹ * x) := P.V.mul' (P.V.ex_inv h).1 hx (by simp)
  exact ⟨red 0 _ _, by rw [P.nsmul_Q A _ hy, mul_inv_cancel_left₀ (P.V.ne_zero h.2)]⟩

end Pl

namespace VF.AVH
variable {P : Pl} {G : Type} [AddCommGroup G] {k a : ℕ} (Φ : P.V.AVH G k (P.e * a : ℕ))

theorem ppow (x : G) : P.V.DV (P.e * a : ℕ) (Φ.f ((P.p ^ a) • x)) := fun l =>
  P.V.of_sub (Φ.nsmul _ x l) (P.V.mul' (k := (P.e * a : ℕ)) (P.ex_ppow a).1 (Φ.mem x l)
    (by simp))

theorem coprime {t : ℕ} (ht : ¬ P.p ∣ t) {x : G} (hx : t • x = 0) :
    P.V.DV (P.e * a : ℕ) (Φ.f x) := fun l => by
  have h := Φ.nsmul t x l
  rw [hx] at h
  have h2 : P.V.D (0 + (P.e * a : ℕ)) ((t : P.L) * Φ.f x l) := by
    rw [zero_add]; exact P.V.of_sub (P.V.symm h) (Φ.zero l)
  exact (P.V.ex_mul_iff (P.ex_nat ht)).1 h2

end VF.AVH

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] (S : Sys ι Ω E) (n M : ℕ)

/-- A set-theoretic section of `G → W`. -/
def secW (γ : S.W n) : S.W M := fun i => red 0 _ (rep (γ i))

/-- The element `1`. -/
def oneW : S.W n := fun _ => red 0 _ 1

variable {S n M}

theorem un_le (h : n ≤ M) (i : ι) : (S.un n i : ℤ) ≤ S.un M i := by
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

theorem secW_sub (hnM : n ≤ M) (γ : S.W n) (i : ι) :
    (S.V i).D (S.un n i) (rep (S.secW n M γ i) - rep (γ i)) :=
  (S.V i).mono (VF.rep_red (VF.rep_mem _)) (un_le hnM i)

theorem _root_.SumProduct.Pl.exists_nsmul' (P : Pl) {A a : ℕ} {g g' : P.V.Q 0 (P.e * A : ℕ)}
    (h : P.V.D (P.e * a : ℕ) (rep g - rep g')) :
    ∃ c : P.V.Q 0 (P.e * A : ℕ), g - g' = (P.p ^ a) • c := by
  rw [Nat.cast_mul] at h
  obtain ⟨c, hc⟩ := P.exists_nsmul (A := A) h
  rw [VF.red_sub (VF.rep_mem _) (VF.rep_mem _), VF.red_rep, VF.red_rep] at hc
  exact ⟨c, hc.symm⟩

theorem W_nsmul (j : ι) {g g' : (S.V j).Q 0 (S.un M j)}
    (h : (S.V j).D (S.un n j) (rep g - rep g')) :
    ∃ c : (S.V j).Q 0 (S.un M j), g - g' = ((S.P j).p ^ (n * S.u j)) • c :=
  (S.P j).exists_nsmul' h

theorem W_single_smul (i : ι) (t : ℕ) (c : (S.V i).Q 0 (S.un M i)) :
    (Pi.single i (t • c) : S.W M) = t • (Pi.single i c : S.W M) :=
  map_nsmul (AddMonoidHom.single (fun i => (S.V i).Q 0 (S.un M i)) i) t c

theorem W_tors (i : ι) (c : (S.V i).Q 0 (S.un M i)) :
    ((S.P i).p ^ (M * S.u i)) • (Pi.single i c : S.W M) = 0 := by
  rw [← W_single_smul, show ((S.P i).p ^ (M * S.u i)) • c = 0 from (S.P i).torsion_Q _ c,
    Pi.single_zero]

/-- An almost homomorphism on `G` only depends on the `i`-th coordinate modulo `p^(n u)`. -/
theorem avh_local {k : ℕ} (hp : Function.Injective fun i => (S.P i).p) {i : ι}
    (Φ : (S.V i).AVH (S.W M) k (S.un n i)) {g g' : S.W M}
    (h : (S.V i).D (S.un n i) (rep (g i) - rep (g' i))) :
    (S.V i).DV (S.un n i) (Φ.f (g - g')) := by
  rw [← univ_sum_single (g - g')]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using Φ.zero
  | insert j s hj ih =>
    rw [sum_insert hj]
    have hj' : (S.V i).DV (S.un n i) (Φ.f (Pi.single j ((g - g') j))) := by
      by_cases e : j = i
      · subst e
        obtain ⟨c, hc⟩ := W_nsmul j h
        rw [show (g - g') j = _ from hc, W_single_smul]
        exact Φ.ppow _
      · refine Φ.coprime (t := (S.P j).p ^ (M * S.u j)) (fun hd => hp.ne e ?_) ?_
        · exact ((Nat.prime_dvd_prime_iff_eq (S.P i).hp.out (S.P j).hp.out).1
            ((S.P i).hp.out.dvd_of_dvd_pow hd)).symm
        · exact W_tors j _
    exact fun l => (S.V i).of_sub (Φ.add _ _ l) ((S.V i).add (hj' l) (ih l))

theorem secW_add {k : ℕ} (hp : Function.Injective fun i => (S.P i).p) (hnM : n ≤ M) {i : ι}
    (Φ : (S.V i).AVH (S.W M) k (S.un n i)) (γ γ' : S.W n) :
    (S.V i).DV (S.un n i) (Φ.f (S.secW n M (γ + γ') - (S.secW n M γ + S.secW n M γ'))) := by
  refine avh_local hp Φ ?_
  have hle := un_le (S := S) hnM i
  have h1 := secW_sub hnM (γ + γ') i
  have h2 := VF.rep_add (γ i) (γ' i)
  have h3 := (S.V i).mono (VF.rep_add (S.secW n M γ i) (S.secW n M γ' i)) hle
  have h4 := secW_sub hnM γ i
  have h5 := secW_sub hnM γ' i
  change (S.V i).D _ (rep (S.secW n M (γ + γ') i) - rep (S.secW n M γ i + S.secW n M γ' i))
  change (S.V i).D _ (rep (S.secW n M (γ + γ') i) - rep (γ i + γ' i)) at h1
  convert (S.V i).sub ((S.V i).sub ((S.V i).add h1 h2) h3) ((S.V i).add h4 h5) using 1
  ring

end Sys

end

end SumProduct
