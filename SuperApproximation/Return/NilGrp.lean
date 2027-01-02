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

public import SuperApproximation.Return.NilMat
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# The concrete `NilTower`

For a representation `ρ : Γ →* SMat q₀ d` and a modulus `Q`, `Wit ρ R Q i g x` says that
`ρ g ≡ exp x` modulo `Q` with `x ∈ lcs R i` and `exp x` integral. `nilU h ρ Q i` is the
subgroup of the `g` having such a witness; for `i = r` it is the kernel of reduction.
`S.tower ρ hQ hK` is the resulting `NilTower`, with coordinates `S.φ ρ Q i g`.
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

variable {q₀ d r n Q : ℕ} {R : Submodule ℚ (QMat d)} {Γ : Type} [Group Γ]

/-! ### Congruences of matrices -/

theorem inM_iff_dv {m : ℕ} {x : SMat q₀ d} : InM (mL q₀ d) m (sqm q₀ d x) ↔ Expansion.Dv m x := by
  rw [inM_mL, Expansion.dv_smat_iff]
  exact forall₂_congr fun i j => Expansion.dv_iff_dvdS.symm

theorem sqm_mem (x : SMat q₀ d) : sqm q₀ d x ∈ mL q₀ d := fun i j => (x i j).2

/-- The matrix of `g`. -/
def gm (ρ : Γ →* SMat q₀ d) (g : Γ) : QMat d := sqm q₀ d (ρ g)

section gm
variable (ρ : Γ →* SMat q₀ d) (g h : Γ)
theorem gm_mem : gm ρ g ∈ mL q₀ d := sqm_mem _
theorem gm_one : gm ρ 1 = 1 := by rw [gm, map_one, map_one]
theorem gm_mul : gm ρ (g * h) = gm ρ g * gm ρ h := by rw [gm, map_mul, map_mul]; rfl
theorem gm_mul_inv : gm ρ g * gm ρ g⁻¹ = 1 := by rw [← gm_mul, mul_inv_cancel, gm_one]
theorem gm_inv_mul : gm ρ g⁻¹ * gm ρ g = 1 := by rw [← gm_mul, inv_mul_cancel, gm_one]
theorem inM_gm_iff {m : ℕ} : InM (mL q₀ d) m (gm ρ g - 1) ↔ Expansion.Dv m (ρ g - 1) := by
  rw [← inM_iff_dv, map_sub, map_one]; rfl
end gm

theorem InM.cong_mul {m : ℕ} {a a' b b' : QMat d} (ha : InM (mL q₀ d) m (a - a'))
    (hb : InM (mL q₀ d) m (b - b')) (ha' : a' ∈ mL q₀ d) (hb0 : b ∈ mL q₀ d) :
    InM (mL q₀ d) m (a * b - a' * b') := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by noncomm_ring]
  exact (ha.mul_r hb0).add (hb.mul_l ha')

theorem InM.cong_inv {m : ℕ} {a a' b b' : QMat d} (ha : InM (mL q₀ d) m (a - a'))
    (hb : b ∈ mL q₀ d) (hb' : b' ∈ mL q₀ d) (h1 : b * a = 1) (h2 : a' * b' = 1) :
    InM (mL q₀ d) m (b - b') := by
  rw [show b - b' = b * (-(a - a') * b') by
    rw [neg_sub, sub_mul, h2, mul_sub, mul_one, ← mul_assoc, h1, one_mul]]
  exact (ha.neg.mul_r hb').mul_l hb

/-! ### Witnesses -/

/-- `ρ g ≡ exp x` modulo `Q`, where `x ∈ lcs R i` and `exp x` is integral. -/
structure Wit (ρ : Γ →* SMat q₀ d) (R : Submodule ℚ (QMat d)) (Q i : ℕ) (g : Γ)
    (x : QMat d) : Prop where
  mem : x ∈ lcs R i
  int : exp x ∈ mL q₀ d
  cong : InM (mL q₀ d) Q (gm ρ g - exp x)

variable {ρ : Γ →* SMat q₀ d} {i : ℕ} {g h : Γ} {x y : QMat d}

theorem Wit.iu (hn : NilLie R r) (w : Wit ρ R Q i g x) : IU q₀ R x := ⟨hn.lcs_le i w.mem, w.int⟩

theorem Wit.of_le (hn : NilLie R r) {j : ℕ} (hij : j ≤ i) (w : Wit ρ R Q i g x) :
    Wit ρ R Q j g x := ⟨hn.lcs_anti hij w.mem, w.int, w.cong⟩

theorem Wit.of_dvd {Q' : ℕ} (hd : Q' ∣ Q) (w : Wit ρ R Q i g x) : Wit ρ R Q' i g x :=
  ⟨w.mem, w.int, w.cong.of_dvd hd⟩

theorem wit_zero (hg : InM (mL q₀ d) Q (gm ρ g - 1)) : Wit ρ R Q i g 0 :=
  ⟨zero_mem _, iu_zero (R := R).2, by rwa [IsNilpotent.exp_zero]⟩

theorem Wit.mul (hn : NilLie R r) (w : Wit ρ R Q i g x) (w' : Wit ρ R Q i h y) :
    Wit ρ R Q i (g * h) (log (exp x * exp y)) :=
  ⟨hn.log_mul_mem' w.mem w'.mem, by rw [hn.exp_log_mul' w.mem w'.mem]; exact mL_mul w.int w'.int,
    by rw [hn.exp_log_mul' w.mem w'.mem, gm_mul]; exact w.cong.cong_mul w'.cong w.int (gm_mem _ _)⟩

theorem Wit.inv (hn : NilLie R r) (w : Wit ρ R Q i g x) : Wit ρ R Q i g⁻¹ (-x) :=
  have hi := (hn.iu_neg (w.iu hn)).2
  ⟨neg_mem w.mem, hi, w.cong.cong_inv (gm_mem _ _) hi (gm_inv_mul _ _)
    (hn.exp_mul_neg (hn.lcs_le i w.mem))⟩

theorem Wit.comm (hn : NilLie R r) (w : Wit ρ R Q i g x) (w' : Wit ρ R Q 0 h y) :
    Wit ρ R Q (i + 1) ⁅g, h⁆ (log (exp x * exp y * exp (-x) * exp (-y))) := by
  have a := w.inv hn
  have b := w'.inv hn
  rw [show ⁅g, h⁆ = g * h * g⁻¹ * h⁻¹ from rfl]
  refine ⟨hn.log_comm_mem w.mem w'.mem, ?_, ?_⟩ <;> rw [hn.exp_log_comm w.mem w'.mem]
  · exact mL_mul (mL_mul (mL_mul w.int w'.int) a.int) b.int
  · simp only [gm_mul]
    exact ((w.cong.cong_mul w'.cong w.int (gm_mem _ _)).cong_mul a.cong (mL_mul w.int w'.int)
      (gm_mem _ _)).cong_mul b.cong (mL_mul (mL_mul w.int w'.int) a.int) (gm_mem _ _)

/-- The elements congruent modulo `Q` to the exponential of an element of `lcs R i`. -/
def nilU (hn : NilLie R r) (ρ : Γ →* SMat q₀ d) (Q i : ℕ) : Subgroup Γ where
  carrier := {g | ∃ x, Wit ρ R Q i g x}
  one_mem' := ⟨0, wit_zero (by rw [gm_one, sub_self]; exact InM.zero)⟩
  mul_mem' := fun ⟨_, w⟩ ⟨_, w'⟩ => ⟨_, w.mul hn w'⟩
  inv_mem' := fun ⟨_, w⟩ => ⟨_, w.inv hn⟩

theorem mem_nilU {hn : NilLie R r} : g ∈ nilU hn ρ Q i ↔ ∃ x, Wit ρ R Q i g x := Iff.rfl

theorem nilU_anti (hn : NilLie R r) : Antitone (nilU hn ρ Q) :=
  fun _ _ hij _ ⟨x, w⟩ => ⟨x, w.of_le hn hij⟩

theorem mem_nilU_bot (hn : NilLie R r) : g ∈ nilU hn ρ Q r ↔ Expansion.Dv Q (ρ g - 1) := by
  rw [← inM_gm_iff]
  refine ⟨fun ⟨x, w⟩ => ?_, fun h => ⟨0, wit_zero h⟩⟩
  have := w.mem
  rw [hn.lcs_bot le_rfl, Submodule.mem_bot] at this
  subst this
  simpa using w.cong

/-- A chosen witness. -/
def wit (ρ : Γ →* SMat q₀ d) (R : Submodule ℚ (QMat d)) (Q i : ℕ) (g : Γ) : QMat d :=
  Classical.epsilon (Wit ρ R Q i g)

theorem wit_spec (hg : ∃ x, Wit ρ R Q i g x) : Wit ρ R Q i g (wit ρ R Q i g) :=
  Classical.epsilon_spec hg

/-- Restriction of a tower to a subgroup. -/
def NilTower.inf {K : Subgroup Γ} {D : ℕ → ℕ} {s t : ℕ} (T : NilTower K Q r D s t)
    (H : Subgroup Γ) (hK : K ≤ H) : NilTower K Q r D s t where
  U i := T.U i ⊓ H
  anti i hi := inf_le_inf_right _ (T.anti i hi)
  le := le_inf T.le hK
  φ := T.φ
  add i hi g hg h hh := T.add i hi g hg.1 h hh.1
  zero i hi g hg := T.zero i hi g hg.1
  β := T.β
  comm_mem i hi g hg h hh := ⟨T.comm_mem i hi g hg.1 h hh.1, by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hg.2 hh.2) (H.inv_mem hg.2)) (H.inv_mem hh.2)⟩
  comm_eq i hi g hg h hh := T.comm_eq i hi g hg.1 h hh.1
  smul := T.smul
  span := T.span

/-! ### Coordinates -/

namespace NilSys
variable (S : NilSys q₀ R r n)

/-- The scaled coordinates of `x` in layer `i`. -/
def co (i : ℕ) (x : QMat d) : QVec (S.D i) := S.M i • (S.L i).co x

theorem co_add (i : ℕ) (x y : QMat d) : S.co i (x + y) = S.co i x + S.co i y := by
  simp only [co, map_add, smul_add]

theorem co_sub (i : ℕ) (x y : QMat d) : S.co i (x - y) = S.co i x - S.co i y := by
  simp only [co, map_sub, smul_sub]

theorem co_zero' {i : ℕ} (hx : x ∈ lcs R (i + 1)) : S.co i x = 0 := by
  simp only [co, (S.L i).co_zero x hx, smul_zero]

theorem co_mem {i : ℕ} (hx : IU q₀ R x) : S.co i x ∈ vL q₀ (S.D i) := by
  have := S.bnd i 1 x 0 hx (iu_zero (R := R)) (InM.one_iff.2 (sub_mem hx.2 (iu_zero (R := R)).2))
  rw [sub_zero] at this
  exact this.mem

theorem co_eq {i : ℕ} (h : x - y ∈ lcs R (i + 1)) : S.co i x = S.co i y :=
  sub_eq_zero.1 ((S.co_sub i _ _).symm.trans (S.co_zero' h))

/-- The top coordinates. -/
abbrev co0 : QMat d →ₗ[ℚ] QVec n := (S.L 0).co

/-- The coordinates of `g` in layer `i` modulo `Q`. -/
def φ (ρ : Γ →* SMat q₀ d) (Q i : ℕ) (g : Γ) : Lay Q (S.D i) := redV Q (S.co i (wit ρ R Q i g))

theorem red_co_eq (hQ : Q ∈ moduli q₀) (i : ℕ) (hx : IU q₀ R x) (hy : IU q₀ R y)
    (hxy : InM (mL q₀ d) Q (exp x - exp y)) : redV Q (S.co i x) = redV Q (S.co i y) := by
  rw [redV_eq_iff' hQ (S.co_mem hx) (S.co_mem hy), ← co_sub]
  exact S.bnd i Q x y hx hy hxy

theorem φ_eq (hQ : Q ∈ moduli q₀) (w : Wit ρ R Q i g x) : S.φ ρ Q i g = redV Q (S.co i x) := by
  have w' := wit_spec ⟨x, w⟩
  refine S.red_co_eq hQ i (w'.iu S.nil) (w.iu S.nil) ?_
  rw [show exp (wit ρ R Q i g) - exp x = (gm ρ g - exp x) - (gm ρ g - exp (wit ρ R Q i g)) by abel]
  exact w.cong.sub w'.cong

/-- The `NilTower` of `R` modulo `Q`. -/
def tower (ρ : Γ →* SMat q₀ d) (hQ : Q ∈ moduli q₀) {K : Subgroup Γ}
    (hK : ∀ g ∈ K, Expansion.Dv Q (ρ g - 1)) : NilTower K Q r S.D S.s n :=
  NilTower.ofZ S.C (nilU S.nil ρ Q) (fun _ _ => nilU_anti S.nil (Nat.le_succ _))
    (fun g hg => (mem_nilU_bot S.nil).2 (hK g hg)) (S.φ ρ Q)
    (fun i _ g ⟨x, w⟩ h ⟨y, w'⟩ => by
      rw [S.φ_eq hQ w, S.φ_eq hQ w', S.φ_eq hQ (w.mul S.nil w'),
        ← redV_add' hQ (S.co_mem (w.iu S.nil)) (S.co_mem (w'.iu S.nil)), ← co_add]
      rw [S.co_eq (S.nil.log_mul_sub w.mem w'.mem)])
    (fun i _ g ⟨x, w⟩ => by
      rw [S.φ_eq hQ (w.of_le S.nil (Nat.le_succ i)), S.co_zero' w.mem, redV_zero' hQ])
    (fun i _ g ⟨x, w⟩ h ⟨y, w'⟩ => ⟨_, w.comm S.nil w'⟩)
    (fun i _ g ⟨x, w⟩ h ⟨y, w'⟩ => by
      rw [S.φ_eq hQ w, S.φ_eq hQ w', S.φ_eq hQ (w.comm S.nil w'),
        S.co_eq (i := i + 1) (S.nil.log_comm_sub w.mem w'.mem),
        co, S.C_eq i x w.mem y w'.mem]
      exact (redV_bil hQ _ (S.co_mem (w.iu S.nil)) (S.co_mem (w'.iu S.nil))).2)
    (S.span Q)

theorem tower_U (hQ : Q ∈ moduli q₀) {K : Subgroup Γ} (hK : ∀ g ∈ K, Expansion.Dv Q (ρ g - 1)) :
    (S.tower ρ hQ hK).U = nilU S.nil ρ Q := rfl

theorem tower_φ (hQ : Q ∈ moduli q₀) {K : Subgroup Γ} (hK : ∀ g ∈ K, Expansion.Dv Q (ρ g - 1)) :
    (S.tower ρ hQ hK).φ = S.φ ρ Q := rfl

/-- `RetInst.fills` with `e₁ = S.M 0 * e`: it suffices that for every integer vector `z`
some `g ∈ X` has a witness whose unscaled top coordinates are `e • z` modulo `Q`, up to the
factor `S.M 0`. -/
theorem fills (hQ : Q ∈ moduli q₀) {X : Set Γ} {e : ℕ}
    (H : ∀ z : Fin n → ℤ, ∃ g ∈ X, ∃ x, Wit ρ R Q 0 g x ∧
      InM (vL q₀ n) Q (S.M 0 • (S.co0 x - e • fun k => (z k : ℚ))))
    (w : Lay Q n) : ∃ g ∈ X, S.φ ρ Q 0 g = (S.M 0 * e) • w := by
  have : NeZero Q := ⟨hQ.1.ne'⟩
  obtain ⟨g, hg, x, wx, hx⟩ := H fun k => (w k).val
  refine ⟨g, hg, ?_⟩
  rw [S.φ_eq hQ wx]
  have hint : e • (fun k => (((w k).val : ℤ) : ℚ) : QVec n) ∈ vL q₀ n :=
    (vL q₀ n).nsmul_mem (int_vL _) e
  have := (redV_eq_iff' hQ (x := S.M 0 • S.co0 x) (S.co_mem (i := 0) (wx.iu S.nil))
    ((vL q₀ n).nsmul_mem hint (S.M 0))).2 (by rw [smul_sub] at hx; exact hx)
  change redV Q (S.M 0 • S.co0 x) = _
  rw [this, ← mul_smul, redV_nsmul' hQ (int_vL _), redV_int hQ]
  congr 1
  funext k
  simp

end NilSys

end

end ProductTheory.Ret
