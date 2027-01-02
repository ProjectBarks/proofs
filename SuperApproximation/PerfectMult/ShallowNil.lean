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

public import SuperApproximation.PerfectMult.ShallowExp
public import TauCeti.RingTheory.Nilpotent.Log

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_add sc_sub sc_neg sc_nat dp_plog dp_pexp deep_iff sc_sc_neg)
open Calculus.Ad
open ModelSetup
open ModelSetup.PO
open scoped commutatorElement

namespace SumProduct.PT

noncomputable section

/-!
# The shallow nilpotent tower at a large prime

`Wt f R n i g x` says that `f g ≡ exp x` modulo `p ^ n` for an integral `x` in the `i`-th term
of the lower central series of `R`. If a subgroup `D` realizes the top layer, it realizes
every layer, and so covers every element having a witness.
-/

open IsNilpotent (exp log)
open ProductTheory.Ret (NilLie lcs brkS brk_mem brkS_le)

/-! ### Properties of large primes -/

/-- `P` holds at all large primes. -/
def Lrg (P : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → P p

namespace Lrg
variable {P Q : ∀ (p : ℕ) [Fact p.Prime], Prop}

theorem imp (h : Lrg P) (h' : ∀ (p : ℕ) [Fact p.Prime], P p → Q p) : Lrg Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun p _ hp => h' p (ha p hp)⟩

theorem and (h : Lrg P) (h' : Lrg Q) : Lrg fun p _ => P p ∧ Q p :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨a + b, fun p _ hp => ⟨ha p (by omega), hb p (by omega)⟩⟩

theorem all {ι : Type*} [Finite ι] {P : ι → ∀ (p : ℕ) [Fact p.Prime], Prop}
    (h : ∀ i, Lrg (P i)) : Lrg fun p _ => ∀ i, P i p := by
  choose f hf using h
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddAbove
  exact ⟨a, fun p _ hp i => hf i p ((ha ⟨i, rfl⟩).trans_lt hp)⟩

theorem lt (k : ℕ) : Lrg fun p _ => k < p := ⟨k, fun _ _ h => h⟩

theorem triv : Lrg fun _ _ => True := ⟨0, fun _ _ _ => trivial⟩

end Lrg

theorem lrg_rat (x : ℚ) : Lrg fun p _ => Ds 0 (x : ℚ_[p]) :=
  Lrg.imp (bnd_rat x).large fun _ _ h => h.mono (by simp)

theorem lrg_mat {D : ℕ} (x : QMat D) : Lrg fun p _ => Dp 0 (tp p x) :=
  Lrg.imp (bnd_mat x).large fun _ _ h => h.mono (by simp)

theorem lrg_vmQ {D E : ℕ} (f : QVec D →ₗ[ℚ] QMat E) :
    Lrg fun p _ => ∀ i x, Dv i x → Dp i (vmQ (p := p) f x) :=
  Lrg.imp (bnd_vmQ f).large fun _ _ h i x hx => (h i x hx).mono (by simp)

theorem lrg_mvQ {D E : ℕ} (f : QMat E →ₗ[ℚ] QVec D) :
    Lrg fun p _ => ∀ i x, Dp i x → Dv i (mvQ (p := p) f x) :=
  Lrg.imp (bnd_mvQ f).large fun _ _ h i x hx => (h i x hx).mono (by simp)

/-! ### The series over `ℚ_p` -/

section Ser
variable {p d : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The `p`-adic span as a rational subspace. -/
abbrev rq (W : Submodule ℚ (QMat d)) : Submodule ℚ (PMat p d) := (sp p W).restrictScalars ℚ

theorem brkS_rq (A B : Submodule ℚ (QMat d)) : brkS (rq p A) (rq p B) = rq p (bS A B) := by
  refine le_antisymm (brkS_le fun x hx y hy => br_sp (fun a ha b hb => mem_bS ha hb) hx hy)
    fun z hz => ?_
  obtain ⟨C⟩ := nonempty_coB (le_rfl : bS A B ≤ bS A B)
  rw [← C.C.reconP hz]
  refine sum_mem fun k _ => ?_
  rw [C.eq, tp_bq, ← Calculus.br_smul_left]
  exact brk_mem ((sp p A).smul_mem _ (tp_sp (C.ha k))) (tp_sp (C.hb k))

theorem lcs_rq (R : Submodule ℚ (QMat d)) (i : ℕ) : lcs (rq p R) i = rq p (lc R i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lcs, ih, brkS_rq]; rfl

theorem mem_lcs {R : Submodule ℚ (QMat d)} {i : ℕ} {x : PMat p d} :
    x ∈ lcs (rq p R) i ↔ x ∈ sp p (lc R i) := by rw [lcs_rq]; rfl

theorem prod_mem_wd {R : Submodule ℚ (QMat d)} (l : List (PMat p d))
    (hl : ∀ x ∈ l, x ∈ sp p R) : l.prod ∈ sp p (wd R l.length) := by
  induction l with
  | nil =>
    have : (1 : QMat d) ∈ wd R 0 := Submodule.subset_span ⟨[], rfl, by simp, rfl⟩
    simpa using tp_sp (p := p) this
  | cons x l ih =>
    rw [List.prod_cons]
    exact bilin_mem_spanP (LinearMap.mul ℚ_[p] (PMat p d)) (R := sp p (wd R (l.length + 1)))
      (fun a ha b hb => by
        change tp p a * tp p b ∈ _
        rw [← map_mul]; exact tp_sp (wd_mul_l hb ha))
      (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-- A nilpotent Lie algebra of rational matrices. -/
structure NAlg (R : Submodule ℚ (QMat d)) (r : ℕ) : Prop where
  lie : bS R R ≤ R
  nil : ∀ l : List (QMat d), r ≤ l.length → (∀ x ∈ l, x ∈ R) → l.prod = 0

theorem NAlg.nilLie {R : Submodule ℚ (QMat d)} {r : ℕ} (h : NAlg R r) : NilLie (rq p R) r where
  lie x hx y hy := br_sp (fun a ha b hb => h.lie (mem_bS ha hb)) hx hy
  nil l hl hl' := by
    have h0 : wd R l.length = ⊥ := eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨m, hm, hm', rfl⟩
      exact h.nil m (hm ▸ hl) hm'))
    have := prod_mem_wd l hl'
    rw [h0] at this
    exact eq_zero_of_sp_bot this

theorem NAlg.bot {R : Submodule ℚ (QMat d)} {r : ℕ} (h : NAlg R r) {x : PMat p d}
    (hx : x ∈ sp p (lc R r)) : x = 0 := by
  rw [lc_eq_bot h.nil] at hx; exact eq_zero_of_sp_bot hx

/-! ### Witnesses -/

variable {G : Type} [Group G]

/-- `f g ≡ exp x` modulo `p ^ n`, with `x` integral in `lc R i`. -/
structure Wt (f : G →* PMat p d) (R : Submodule ℚ (QMat d)) (n i : ℕ) (g : G)
    (x : PMat p d) : Prop where
  mem : x ∈ sp p (lc R i)
  int : Dp 0 x
  cong : Dp n (f g - exp x)

/-- The setting at one prime. -/
structure Ctx (f : G →* PMat p d) (R : Submodule ℚ (QMat d)) (r : ℕ) : Prop where
  alg : NAlg R r
  big : d < p
  int : ∀ g, Dp 0 (f g)

variable {f : G →* PMat p d} {R : Submodule ℚ (QMat d)} {r n i : ℕ} {g h : G} {x y : PMat p d}

theorem wt_zero (hg : Dp n (f g - 1)) : Wt f R n i g 0 :=
  ⟨zero_mem _, Dp.zero _, by rwa [IsNilpotent.exp_zero]⟩

theorem wt_one : Wt f R n i 1 0 := wt_zero (by rw [map_one, sub_self]; exact Dp.zero _)

theorem Wt.up (w : Wt f R n i g x) (hx : x ∈ sp p (lc R (i + 1))) : Wt f R n (i + 1) g x :=
  ⟨hx, w.int, w.cong⟩

namespace Ctx
variable (C : Ctx f R r)
include C

theorem root (w : Wt f R n i g x) : x ∈ sp p R := sp_mono (lc_le C.alg.lie i) w.mem

theorem nilp (w : Wt f R n i g x) : IsNilpotent x := C.alg.nilLie.nilp (C.root w)

theorem eint (w : Wt f R n i g x) : Dp 0 (exp x) := dp_exp0 C.big (C.nilp w) w.int

theorem of_log {j : ℕ} {z : PMat p d} (hz : z ∈ sp p (lc R j)) (he : Dp 0 (exp z))
    (hc : Dp n (f g - exp z)) : Wt f R n j g z := by
  have hz' : z ∈ rq p R := sp_mono (lc_le C.alg.lie j) hz
  refine ⟨hz, ?_, hc⟩
  rw [← C.alg.nilLie.log_exp hz']
  exact dp_log C.big (IsNilpotent.isNilpotent_exp_sub_one (C.alg.nilLie.nilp hz'))
    (he.sub Dp.one) le_rfl

theorem mul (w : Wt f R n i g x) (w' : Wt f R n i h y) :
    Wt f R n i (g * h) (log (exp x * exp y)) ∧ log (exp x * exp y) - (x + y) ∈ sp p (lc R (i + 1)) := by
  have N := C.alg.nilLie (p := p)
  have hx := mem_lcs.2 w.mem
  have hy := mem_lcs.2 w'.mem
  refine ⟨C.of_log (mem_lcs.1 (N.log_mul_mem' hx hy)) ?_ ?_, mem_lcs.1 (N.log_mul_sub hx hy)⟩
  · rw [N.exp_log_mul' hx hy]; exact (C.eint w).mul' (C.eint w') le_rfl
  · rw [N.exp_log_mul' hx hy, map_mul]; exact cg_mul w.cong w'.cong (C.eint w) (C.int h)

theorem inv (w : Wt f R n i g x) : Wt f R n i g⁻¹ (-x) :=
  ⟨neg_mem w.mem, w.int.neg, cg_inv w.cong (C.int _)
    (dp_exp0 C.big (C.nilp w).neg w.int.neg) (f_inv_mul g)
    (C.alg.nilLie.exp_mul_neg (C.root w))⟩

theorem pow (w : Wt f R n i g x) (k : ℕ) : Wt f R n i (g ^ k) ((k : ℚ_[p]) • x) := by
  refine ⟨Submodule.smul_mem _ _ w.mem, (ds_smul_dp (Ds.nat k) w.int).mono le_rfl, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, C.alg.nilLie.exp_nsmul (C.root w), map_pow]
  exact cg_pow (C.int g) (C.eint w) w.cong k

theorem pert (w : Wt f R n i g x) (hy : y ∈ sp p (lc R i)) (hy0 : Dp 0 y) (e : Dp n (x - y)) :
    Wt f R n i g y :=
  ⟨hy, hy0, w.cong.trans (cg_exp C.big (C.nilp w)
    (C.alg.nilLie.nilp (sp_mono (lc_le C.alg.lie i) hy)) w.int hy0 e)⟩

theorem comm (w : Wt f R n i g x) (w' : Wt f R n 0 h y) :
    Wt f R n (i + 1) ⁅g, h⁆ (log (exp x * exp y * exp (-x) * exp (-y))) ∧
      log (exp x * exp y * exp (-x) * exp (-y)) - br x y ∈ sp p (lc R (i + 2)) := by
  have N := C.alg.nilLie (p := p)
  have hx := mem_lcs.2 w.mem
  have hy : y ∈ rq p R := w'.mem
  have a := C.inv w
  have b := C.inv w'
  have e1 : Dp 0 (exp x * exp y) := (C.eint w).mul' (C.eint w') le_rfl
  have e2 : Dp 0 (exp x * exp y * exp (-x)) := e1.mul' (C.eint a) le_rfl
--
  refine ⟨C.of_log (mem_lcs.1 (N.log_comm_mem hx hy)) ?_ ?_, mem_lcs.1 (N.log_comm_sub hx hy)⟩
  · rw [N.exp_log_comm hx hy]; exact e2.mul' (C.eint b) le_rfl
  · rw [N.exp_log_comm hx hy, commutatorElement_def]
    simp only [map_mul]
    exact cg_mul (cg_mul (cg_mul w.cong w'.cong (C.eint w) (C.int h)) a.cong e1 (C.int _)) b.cong e2 (C.int _)

/-! ### Realized lattices -/

/-- `x` is realized in layer `i` by an element of `D`. -/
def Rl (f : G →* PMat p d) (R : Submodule ℚ (QMat d)) (D : Subgroup G) (n i : ℕ)
    (x : PMat p d) : Prop :=
  x ∈ sp p (lc R i) ∧ Dp 0 x ∧ ∃ h ∈ D, ∃ y, Wt f R n i h y ∧ y - x ∈ sp p (lc R (i + 1))

/-- The lattice of realized elements. -/
def rl (D : Subgroup G) (n i : ℕ) : AddSubgroup (PMat p d) where
  carrier := {x | Rl f R D n i x}
  zero_mem' := ⟨zero_mem _, Dp.zero _, 1, one_mem _, 0, wt_one, by simp⟩
  add_mem' := by
    rintro x x' ⟨x1, x2, g, g1, y, w, e⟩ ⟨x1', x2', g', g1', y', w', e'⟩
    obtain ⟨w2, e2⟩ := C.mul w w'
    refine ⟨add_mem x1 x1', x2.add x2', _, mul_mem g1 g1', _, w2, ?_⟩
    have := add_mem e2 (add_mem e e')
    rwa [sub_add_sub_comm, sub_add_sub_cancel] at this
  neg_mem' := by
    rintro x ⟨x1, x2, g, g1, y, w, e⟩
    exact ⟨neg_mem x1, x2.neg, _, inv_mem g1, _, C.inv w, by rwa [neg_sub_neg, ← neg_sub, neg_mem_iff]⟩

variable {D : Subgroup G}

theorem cl_rl : Cl (sp p (lc R i)) (C.rl D n i) where
  mem x hx := hx.1
  int x hx := hx.2.1
  smul c hc x := by
    rintro ⟨x1, x2, g, g1, y, w, e⟩
    obtain ⟨k, hk⟩ := exists_nat_ds hc n
    have w' := C.pow w k
    have d1 : Dp n ((k : ℚ_[p]) • x - c • x) := by
      rw [← sub_smul, ← neg_sub, neg_smul]
      exact ((ds_smul_dp hk x2).mono (by omega)).neg
    have w2 := C.pert w' (sub_mem w'.mem (sub_mem (Submodule.smul_mem _ _ x1)
      (Submodule.smul_mem _ _ x1))) (w'.int.sub (d1.mono (by omega)))
      (by rwa [sub_sub_cancel])
    refine ⟨Submodule.smul_mem _ _ x1, (ds_smul_dp hc x2).mono le_rfl, _, pow_mem g1 k, _, w2, ?_⟩
    rw [show (k : ℚ_[p]) • y - ((k : ℚ_[p]) • x - c • x) - c • x = (k : ℚ_[p]) • (y - x) by
      rw [smul_sub]; abel]
    exact Submodule.smul_mem _ _ e

/-- Realizing the fixed elements of a spanning family realizes the layer. -/
theorem near_rl {S : Set (QMat d)} (K : Co S (lc R i)) (hK : K.Ok 0 p)
    (h : ∀ j, ∃ y ∈ C.rl D n i, y - tp p (K.v j) ∈ sp p (lc R (i + 1))) :
    ∀ x ∈ sp p (lc R i), Dp 0 x → x ∈ C.rl D n i := fun x hx h0 => by
  have e0 : ∀ z : PMat p d, ModelSetup.PO.pw 0 z = z := fun z => by simp [ModelSetup.PO.pw]
  obtain ⟨y, ⟨-, -, g, g1, z, w, e⟩, e'⟩ := K.near (c := 0) (F := lc R (i + 1)) hK C.cl_rl
    (fun j => by rw [e0]; exact h j) x hx h0
  rw [show 0 + 0 = 0 from rfl, e0] at e'
  exact ⟨hx, h0, g, g1, z, w, by simpa using add_mem e e'⟩

/-- One step down the series. -/
theorem step (w : Wt f R n i g x) (hx : x ∈ C.rl D n i) :
    ∃ h ∈ D, ∃ z, Wt f R n (i + 1) (h⁻¹ * g) z := by
  obtain ⟨-, -, h, h1, y, w', e⟩ := hx
  obtain ⟨w2, e2⟩ := C.mul (C.inv w') w
  refine ⟨h, h1, _, w2.up ?_⟩
  have := sub_mem e2 e
  rwa [show ∀ a b c : PMat p d, a - (-b + c) - (b - c) = a from fun a b c => by abel] at this

/-- Descent through all layers. -/
theorem descend (hD : ∀ i < r, ∀ x ∈ sp p (lc R i), Dp 0 x → x ∈ C.rl D n i) :
    ∀ k i, i + k = r → ∀ g x, Wt f R n i g x → ∃ h ∈ D, Dp n (f (h⁻¹ * g) - 1) := by
  intro k
  induction k with
  | zero =>
    rintro i rfl g x w
    obtain rfl := C.alg.bot w.mem
    exact ⟨1, one_mem _, by simpa using w.cong⟩
  | succ k ih =>
    intro i hi g x w
    obtain ⟨h, h1, z, w'⟩ := C.step w (hD i (by omega) x w.mem w.int)
    obtain ⟨h', h2, e⟩ := ih (i + 1) (by omega) _ _ w'
    exact ⟨h * h', mul_mem h1 h2, by rwa [_root_.mul_inv_rev, mul_assoc]⟩

/-- Realizing layer `i + 1` from layers `i` and `0`. -/
theorem rl_succ (K : CoB (lc R i) R (lc R (i + 1))) (hK : K.C.Ok 0 p)
    (hab : ∀ j, Dp 0 (tp p (K.a j)) ∧ Dp 0 (tp p (K.b j)))
    (h1 : ∀ x ∈ sp p (lc R i), Dp 0 x → x ∈ C.rl D n i)
    (h0 : ∀ x ∈ sp p (lc R 0), Dp 0 x → x ∈ C.rl D n 0) :
    ∀ x ∈ sp p (lc R (i + 1)), Dp 0 x → x ∈ C.rl D n (i + 1) :=
  C.near_rl K.C hK fun j => by
    have ha : tp p (K.a j) ∈ sp p (lc R i) := tp_sp (K.ha j)
    have hb : tp p (K.b j) ∈ sp p R := tp_sp (K.hb j)
    obtain ⟨-, -, g, g1, y, w, e⟩ := h1 _ ha (hab j).1
    obtain ⟨-, -, g', g1', z, w', e'⟩ := h0 _ hb (hab j).2
    obtain ⟨w2, e2⟩ := C.comm w w'
    refine ⟨_, ⟨w2.mem, w2.int, _, mul_mem (mul_mem (mul_mem g1 g1') (inv_mem g1)) (inv_mem g1'),
      _, w2, by simp⟩, ?_⟩
    have f1 : ∀ a ∈ lc R (i + 1), ∀ b ∈ R, bq a b ∈ lc R (i + 2) := fun a ha b hb => mem_bS ha hb
    have f2 : ∀ a ∈ lc R i, ∀ b ∈ lc R 1, bq a b ∈ lc R (i + 2) := fun a ha b hb => bq_mem_lc2 ha hb
    have f3 : ∀ a ∈ lc R (i + 1), ∀ b ∈ lc R 1, bq a b ∈ lc R (i + 2) := fun a ha b hb =>
      mem_bS ha (lc_le C.alg.lie 1 hb)
    have := add_mem e2 (add_mem (add_mem (br_sp f1 e hb) (br_sp f2 ha e')) (br_sp f3 e e'))
    rw [K.eq, tp_bq]
    convert this using 1
    simp only [Calculus.br_sub_left, Calculus.br_sub_right]; abel

end Ctx
end Ser

/-! ### Uniformity -/

theorem lrg_co {d : ℕ} {S : Set (QMat d)} {W : Submodule ℚ (QMat d)} (K : Co S W) :
    Lrg fun p _ => K.Ok 0 p :=
  (lrg_mvQ K.co).imp fun _ _ h x hx => (h 0 x hx).mono (by simp)

/-- At large primes, realizing the top layer realizes all layers. -/
theorem lrg_fill {d r : ℕ} {R : Submodule ℚ (QMat d)} (hR : NAlg R r) :
    Lrg fun p _ => ∀ {G : Type} [Group G] (f : G →* PMat p d), (∀ g, Dp 0 (f g)) →
      ∀ (D : Subgroup G) (n : ℕ),
      (∀ x ∈ sp p R, Dp 0 x → Ctx.Rl f R D n 0 x) →
      ∀ g x, Wt f R n 0 g x → ∃ h ∈ D, Dp n (f (h⁻¹ * g) - 1) := by
  let K : ∀ i : Fin r, CoB (lc R i) R (lc R (i + 1)) := fun i => (nonempty_coB le_rfl).some
  refine ((Lrg.lt d).and (Lrg.all fun i : Fin r => (lrg_co (K i).C).and
    (Lrg.all fun j => (lrg_mat ((K i).a j)).and (lrg_mat ((K i).b j))))).imp ?_
  rintro p _ ⟨hd, hK⟩ G _ f hf D n h0 g x w
  have C : Ctx f R r := ⟨hR, hd, hf⟩
  have key : ∀ i ≤ r, ∀ x ∈ sp p (lc R i), Dp 0 x → x ∈ C.rl D n i := fun i => by
    induction i with
    | zero => exact fun _ => h0
    | succ i ih => exact fun hi => C.rl_succ (K ⟨i, hi⟩) (hK _).1 (hK _).2 (ih (by omega)) h0
  exact C.descend (fun i hi => key i hi.le) r 0 (zero_add r) g x w

end

end SumProduct.PT
