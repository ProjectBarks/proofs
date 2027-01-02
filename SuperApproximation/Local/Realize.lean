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

public import SuperApproximation.Nori.Exp
public import SuperApproximation.Local.CentralPolynomial
public import SuperApproximation.Local.Progressions

/-!
# Realization of sums of products of scalars
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Lc

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball gens)
open Calculus (Dp LieLat sc sc_sc sc_zero sc_add sc_sub sc_neg sc_sum sc_neg_sc sc_sc_neg sc_zsmul dp_sc Sys DvdPow ball_one ball_of_mem ball_mono ball_le ball_mul ball_inv ball_ball ball_conj)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' Gen GenMod brSum adSum Fam)
open Calculus.Ad
open Calculus.Ad.Comp
open Calculus.Ad.Cfg
open Real (exp log)
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

section Abs
variable {p D : ℕ} [Fact p.Prime]

theorem lprod_sc (e : PMat p D) (j : ℤ) (L : List (PMat p D)) :
    lprod e (L.map (sc j)) = sc (L.length * j) (lprod e L) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, lprod_cons, lprod_cons, ih, sc_mul, mul_sc, sc_sc, List.length_cons]
    exact sc_congr (by push_cast; ring) _

variable {G : Type} {n₂ n₃ : ℕ}

theorem sp_sc (e : PMat p D) (j : ℤ) (f : G → PMat p D) (a : Fin n₃ → Fin n₂ → G) :
    SEx.sp e (fun g => sc j (f g)) a = sc (n₂ * j) (SEx.sp e f a) := by
  rw [SEx.sp, SEx.sp, sc_sum]
  refine sum_congr rfl fun l _ => ?_
  have := lprod_sc e j (List.ofFn fun k => f (a l k))
  rwa [List.length_ofFn, List.map_ofFn] at this

theorem ev_sc (e : PMat p D) (j : ℤ) (f : G → PMat p D) (E : SEx G n₂ n₃) :
    E.ev e (fun g => sc j (f g)) = sc (n₂ * j) (E.ev e f) := by
  rw [SEx.ev, SEx.ev, sp_sc, sp_sc, sc_sub]

end Abs

variable {X : Cfg M} {f : Fin M.𝔤.r} (P : CPoly f) {N : ℕ} (W : X.S.Summer N)
  (h : Fin (P.s + 1) → gen Ω)

theorem xi_mul_mem {i : X.I} (hi : (cp i).i = f) (g : gen Ω) {s : ℤ} {x : Vc i}
    (hx : x ∈ (cp i).lat.F s) : xi P h i g * x ∈ (cp i).lat.F s := by
  have hxV := F_Vq hx
  have e1 : xi P h i g * x = ∑ σ, P.c σ • act i (wd σ (slot P h g)) x := by
    rw [← (loc_xi P h hi g).apq hxV, xi, CPoly.val, apq_mul, apq_e (apq_mem _ _)]
    simp only [mlEval_eq, apq_sum, mul_sum, mul_smul_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [act, ← map_wd, ← Int.cast_smul_eq_zsmul ℚ_[_root_.Calculus.Ad.Cfg.pr i], apq_smul, Int.cast_smul_eq_zsmul,
      mul_smul_comm, proj_apq _ (gP_mem_Env _) hxV, e_fix (F_V hx)]
  rw [e1]
  exact sum_mem fun σ _ => zsmul_mem (conj_F _ i hx) _

/-- Iterated realization. -/
def rprod (L : List (gen Ω)) (y : gen Ω) : gen Ω := L.foldr (real P W h) y

/-- The length of an iterated realization. -/
def rlen (len s mx : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | n + 1, B => len * (s + 1 + mx * rlen len s mx n B + (s + 1))

theorem rprod_mem (L : List (gen Ω)) {y : gen Ω} (hy : y ∈ X.S.H) : rprod P W h L y ∈ X.S.H := by
  induction L with
  | nil => exact hy
  | cons g L ih => exact real_mem P W h g ih

theorem rprod_ball {A : Set (gen Ω)} {B : ℕ} (hh : ∀ k, k ≠ 0 → h k ∈ A) (L : List (gen Ω))
    (hL : ∀ g ∈ L, g ∈ A) {y : gen Ω} (hy : y ∈ ball A B) :
    rprod P W h L y ∈ ball A (rlen W.len P.s P.mx L.length B) := by
  induction L with
  | nil => exact hy
  | cons g L ih =>
    exact real_ball P W h hh (hL g List.mem_cons_self)
      (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))

theorem lg_rprod (hn : P.nw ≤ N) {i : X.I} (hi : (cp i).i = f) (L : List (gen Ω)) {y : gen Ω}
    (hy : y ∈ X.S.H) :
    lprod (cp i).e (L.map (xi P h i)) * _root_.Calculus.Ad.Cfg.lg i y ∈ (cp i).lat.F (dp X.na i) ∧
    _root_.Calculus.Ad.Cfg.lg i (rprod P W h L y) - (W.D ^ L.length) • (lprod (cp i).e (L.map (xi P h i)) * _root_.Calculus.Ad.Cfg.lg i y) ∈
      (cp i).lat.F (mf i) := by
  induction L with
  | nil =>
    simp only [List.map_nil, lprod_nil, e_fix (F_V (lg_mem' hy i)), List.length_nil, pow_zero,
      one_smul]
    exact ⟨lg_mem' hy i, by change _root_.Calculus.Ad.Cfg.lg i y - _root_.Calculus.Ad.Cfg.lg i y ∈ _; rw [sub_self]; exact zero_mem _⟩
  | cons g L ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_cons, lprod_cons, mul_assoc, List.length_cons, pow_succ']
    refine ⟨xi_mul_mem P h hi g h1, ?_⟩
    have h3 := lg_real P W h hn hi g (rprod_mem P W h L hy) le_rfl (zsmul_mem h1 _) h2
    rwa [mul_smul_comm, smul_smul] at h3

variable {n₂ n₃ : ℕ}

/-- One term of a sum of products. -/
def rterm (b : gen Ω) (a : Fin n₂ → gen Ω) : gen Ω := rprod P W h (List.ofFn a) b

/-- The realization of a difference of sums of products. -/
def rex (b : gen Ω) (E : SEx (gen Ω) n₂ n₃) : gen Ω :=
  sumF W fun q : Fin n₃ × Bool => if q.2 then rterm P W h b (E.u q.1) else (rterm P W h b (E.w q.1))⁻¹

theorem rex_mem {b : gen Ω} (hb : b ∈ X.S.H) (E : SEx (gen Ω) n₂ n₃) : rex P W h b E ∈ X.S.H :=
  sumF_mem W fun q => by
    split_ifs
    exacts [rprod_mem P W h _ hb, inv_mem (rprod_mem P W h _ hb)]

theorem rex_ball {A : Set (gen Ω)} {B : ℕ} (hh : ∀ k, k ≠ 0 → h k ∈ A) {b : gen Ω}
    (hb : b ∈ ball A B) {E : SEx (gen Ω) n₂ n₃} (hE : E.All (· ∈ A)) :
    rex P W h b E ∈ ball A (W.len * rlen W.len P.s P.mx n₂ B) := by
  have key : ∀ a : Fin n₂ → gen Ω, (∀ k, a k ∈ A) →
      rterm P W h b a ∈ ball A (rlen W.len P.s P.mx n₂ B) := fun a ha => by
    have := rprod_ball P W h hh (List.ofFn a) (fun g hg => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg; exact ha k) hb
    rwa [List.length_ofFn] at this
  refine sumF_ball W fun q => ?_
  split_ifs
  exacts [key _ fun k => (hE q.1 k).1, ball_inv (key _ fun k => (hE q.1 k).2)]

theorem lg_rex (hn : P.nw ≤ N) (hn₃ : 2 * n₃ ≤ N) {i : X.I} (hi : (cp i).i = f) {b : gen Ω}
    (hb : b ∈ X.S.H) (E : SEx (gen Ω) n₂ n₃) :
    _root_.Calculus.Ad.Cfg.lg i (rex P W h b E) - (W.D ^ (n₂ + 1)) • (E.ev (cp i).e (xi P h i) * _root_.Calculus.Ad.Cfg.lg i b) ∈
      (cp i).lat.F (mf i) := by
  let v : (Fin n₂ → gen Ω) → Vc i := fun a =>
    (W.D ^ n₂) • (lprod (cp i).e (List.ofFn fun k => xi P h i (a k)) * _root_.Calculus.Ad.Cfg.lg i b)
  have key : ∀ a, _root_.Calculus.Ad.Cfg.lg i (rterm P W h b a) - v a ∈ (cp i).lat.F (mf i) := fun a => by
    have := (lg_rprod P W h hn hi (List.ofFn a) hb).2
    rwa [List.length_ofFn, List.map_ofFn] at this
  have hmem : ∀ a : Fin n₂ → gen Ω, rterm P W h b a ∈ X.S.H := fun a => rprod_mem P W h _ hb
  have h1 := lg_sumF W (ι := Fin n₃ × Bool) (by simpa [mul_comm] using hn₃)
    (y := fun q => if q.2 then rterm P W h b (E.u q.1) else (rterm P W h b (E.w q.1))⁻¹)
    (fun q => by split_ifs; exacts [hmem _, inv_mem (hmem _)]) (i := i) le_rfl
    (fun q => if q.2 then v (E.u q.1) else -v (E.w q.1)) fun q => by
      obtain ⟨l, _ | _⟩ := q
      · simp only [Bool.false_eq_true, ite_false]
        rw [lg_inv' (hmem _), neg_sub_neg]; exact F_symm (key _)
      · exact key _
  have e : (W.D ^ (n₂ + 1)) • (E.ev (cp i).e (xi P h i) * _root_.Calculus.Ad.Cfg.lg i b) =
      W.D • ∑ q : Fin n₃ × Bool, if q.2 then v (E.u q.1) else -v (E.w q.1) := by
    rw [pow_succ', ← smul_smul, SEx.ev, SEx.sp, SEx.sp, sub_mul, sum_mul, sum_mul, smul_sub,
      smul_sum, smul_sum, Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp only [v, ite_true, Bool.false_eq_true, ite_false, sum_neg_distrib, sub_eq_add_neg]
  rw [e]; exact h1

end

end StrongApprox.Lc
